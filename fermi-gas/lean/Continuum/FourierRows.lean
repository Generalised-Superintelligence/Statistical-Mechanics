module

public import Continuum.KernelTrace
public import Continuum.CountKernel

/-!
# Rows of the restricted Fourier transform

In angular frequency units the normalization is (2π) to the power
−d/2. The Gram kernel is the inverse Fourier transform of the sea
indicator evaluated at the difference of the two spatial points.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set FourierTransform
open scoped ComplexConjugate RealInnerProductSpace FourierTransform Pointwise
open Continuum.FiniteKernel Continuum.KernelProduct Continuum.CountKernel
namespace Continuum.FourierRows

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D Γ : Set E}

def phase (p x : E) := Complex.exp ((↑(-⟪p,x⟫):ℂ) * Complex.I)

def wave (p x : E) := (↑(Real.sqrt (unitMass E)):ℂ) * phase p x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem phase_norm (p x : E) : ‖phase p x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem amplitude (p x : E) : ‖wave p x‖ = Real.sqrt (unitMass E) := by
  rw [wave,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]

theorem bounded : FiniteKernel.Bounded (wave (E := E)) (Real.sqrt (unitMass E)) := by
  refine ⟨?_,fun p x => (amplitude p x).le⟩
  apply Continuous.measurable
  unfold Function.uncurry wave phase
  fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem correlation (p x z : E) :
    conj (wave p x) * wave p z = (unitMass E : ℂ) * phase p (z-x) := by
  have a : conj (phase p x) * phase p z = phase p (z-x) := by
    rw [phase,phase,phase,← Complex.exp_conj,← Complex.exp_add,map_mul,Complex.conj_ofReal,
      Complex.conj_I,inner_sub_right]
    congr 1
    push_cast
    ring
  rw [wave,wave,map_mul,Complex.conj_ofReal,mul_mul_mul_comm,← sq,← Complex.ofReal_pow,
    Real.sq_sqrt (by unfold unitMass; positivity),a]

theorem kernel_eq (m : MeasurableSet Γ) (x : E) :
    kernel Γ x = (unitMass E:ℂ) * ∫ p in Γ, phase p x := by
  rw [kernel,Real.fourier_eq',Complex.real_smul,
    ← integral_indicator (f := fun p => phase p x) m]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  by_cases h : p ∈ Γ
  · simp only [SpectralBody.flag,indicator_of_mem h,smul_eq_mul,mul_one,phase,real_inner_smul_right]
    rw [show -2*π*((2*π)⁻¹ * ⟪p,x⟫) = -⟪p,x⟫ by field_simp]
  · simp [h,SpectralBody.flag]

theorem gram_kernel (m : MeasurableSet Γ) (x z : E) :
    KernelProduct.product (volume.restrict Γ) wave x z = kernel Γ (z-x) := by
  simp only [KernelProduct.product,correlation,integral_const_mul,kernel_eq m]

theorem mass_eq (D : Set E) (Γ : Set E) :
    (∫ p in Γ, energy (volume.restrict D) wave p) = volume.real D * (unitMass E * volume.real Γ) := by
  have j : 0 ≤ unitMass E := by unfold unitMass; positivity
  simp only [energy,amplitude,Real.sq_sqrt j,integral_const,measureReal_restrict_apply_univ,smul_eq_mul]
  ring

theorem square_eq (m : MeasurableSet Γ) (D : Set E) :
    (∫ x in D, energy (volume.restrict D) (KernelProduct.product (volume.restrict Γ) wave) x)
      = mass D D Γ := by
  simp only [energy,gram_kernel m,mass,density]

end Continuum.FourierRows
