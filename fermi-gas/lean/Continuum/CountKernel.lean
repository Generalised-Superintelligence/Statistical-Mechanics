module

public import Continuum.ConvexSpectrum

/-!
# Two formulas for the variance integral

We take the Fourier projection in angular units. The squared kernel
integrated across a cut equals its mass on the region minus the
integral on two copies of the region.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory FourierTransform
open scoped FourierTransform Pointwise
open Set Continuum.Dilation Continuum.SpectralBody
namespace Continuum.CountKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D F Γ : Set E}

def unitMass (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  ((2*π)^Module.finrank ℝ E)⁻¹

def kernel (Γ : Set E) (x : E) :=
  unitMass E • 𝓕 (flag Γ) ((2*π)⁻¹ • x)

def density (Γ : Set E) (x : E) := ‖kernel Γ x‖^2

def mass (D F Γ : Set E) := ∫ x in D, ∫ y in F, density Γ (y-x)

def variance (D Γ : Set E) := mass D Dᶜ Γ

def sectionAt (F : Set E) (z : E) := (fun x => z+x) ⁻¹' F

theorem density_eq (Γ : Set E) (x : E) :
    density Γ x = unitMass E ^ 2 * weight Γ ((2*π)⁻¹ • x) := by
  rw [density,kernel,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,weight]

variable (m : MeasurableSet Γ) (b : volume Γ < ⊤)
include m b

theorem integral_density : Integrable (density Γ) := by
  simp_rw [show density Γ = fun x => unitMass E ^ 2 * weight Γ ((2*π)⁻¹ • x) from
    funext (density_eq Γ)]
  exact ((SpectralBody.integrable m b).comp_smul (by positivity)).const_mul _

omit m b in
theorem scale (g : E → ℝ) :
    (∫ x, density Γ x * g x) =
      unitMass E * ∫ x, weight Γ x * g ((2*π) • x) := by
  have h := volume.integral_comp_smul_of_nonneg
    (fun x => density Γ x * g x) (2*π) (hR := by positivity)
  simp only [density_eq,inv_smul_smul₀ (by positivity : 2*π ≠ 0),
    mul_assoc,integral_const_mul,smul_eq_mul] at h
  apply mul_left_cancel₀ (show unitMass E ≠ 0 by unfold unitMass; positivity)
  rw [← mul_assoc,← sq]
  simp only [density_eq,mul_assoc,integral_const_mul]
  exact h.symm

theorem total_density : ∫ x, density Γ x = unitMass E * volume.real Γ := by
  simpa only [mul_one,SpectralBody.total m b] using scale (Γ := Γ) (fun _ => 1)

variable (h : MeasurableSet F) (fin : volume D < ⊤)
include h fin

theorem cut :
    IntegrableOn (fun x => ∫ y in F, density Γ (y-x)) D ∧
    mass D F Γ = ∫ z, density Γ z * volume.real (D ∩ sectionAt F z) := by
  let H := (fun p : E × E => p.2+p.1) ⁻¹' F
  let f := H.indicator (fun p => density Γ p.2)
  have hi : Integrable f ((volume.restrict D).prod volume) := by
    have j : Integrable (fun _ : E => (1 : ℝ)) (volume.restrict D) := integrableOn_const fin.ne
    have k := (j.mul_prod (integral_density m b)).indicator (show MeasurableSet H from
      h.preimage (by fun_prop))
    simpa only [one_mul] using k
  have e : (fun x => ∫ y in F, density Γ (y-x)) = fun x => ∫ z, f (x,z) := by
    funext x
    rw [← integral_indicator h,← integral_add_right_eq_self _ x]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      by_cases a : z+x ∈ F <;> simp [f,H,indicator,a]
  unfold mass
  rw [e]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap (f := fun x z => f (x,z)) hi]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    have j : MeasurableSet (sectionAt F z) := h.preimage (by fun_prop)
    change (∫ x in D, (sectionAt F z).indicator (fun _ => density Γ z) x) = _
    rw [integral_indicator_const _ j,smul_eq_mul,Measure.real,Measure.restrict_apply j,
      inter_comm,mul_comm]
    rfl

omit h in
theorem by_loss (d : MeasurableSet D) :
    variance D Γ = ∫ z, density Γ z * loss volume D z :=
  (cut m b d.compl fin).2

omit h in
theorem difference (d : MeasurableSet D) :
    variance D Γ = volume.real D * (unitMass E * volume.real Γ) - mass D D Γ := by
  have i := (cut m b d fin).1
  have j := (cut m b d.compl fin).1
  rw [eq_sub_iff_add_eq,variance,mass,mass,← integral_add j i]
  have a (x : E) :
      (∫ y in Dᶜ, density Γ (y-x)) + (∫ y in D, density Γ (y-x)) = unitMass E * volume.real Γ := by
    rw [add_comm,integral_add_compl d ((integral_density m b).comp_sub_right x),
      integral_sub_right_eq_self,total_density m b]
  simp_rw [a,setIntegral_const,smul_eq_mul]

end Continuum.CountKernel
