module

public import Continuum.HalfPhase
public import Continuum.OffBandLogProduct
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiating the phase difference without a principal value
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate InnerProductSpace
open scoped Real
open Continuum.Band (Dom kernel)
open Continuum.RoundWindow (reference)
open Continuum.IntervalHalf (half)
open Continuum.OffBandLog (band ell divided)
open Continuum.HalfPhase (μ square Test twist U flow)
open Continuum.TiltBound (tilt)
namespace Continuum.HalfKernel

local notation "Γ" => (reference ℝ)
local notation "Op" => (Dom Γ →L[ℂ] Dom Γ)

def angle (z : ℝ × ℝ) := (ell z.1 - ell z.2) / (2*π)

def motion (v : ℝ) (z : ℝ × ℝ) :=
  Complex.exp (↑(v * angle z) * (-Complex.I))

def changeKernel (v : ℝ) (z : ℝ × ℝ) : ℂ :=
  (Complex.I / (2 * (π:ℂ))) * (motion v z - 1) / ↑(z.1-z.2)

def speed (z : ℝ × ℝ) := divided z.1 z.2 / (4 * π^2)

def rate (v : ℝ) (z : ℝ × ℝ) : ℂ := ↑(speed z) * motion v z

theorem identity (v : ℝ) (z : ℝ × ℝ) :
    motion v z = conj (twist v z.1) * twist v z.2 := by
  unfold motion angle twist
  rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem modulus (v : ℝ) (z : ℝ × ℝ) : ‖motion v z‖ = 1 := by
  rw [identity,norm_mul,RCLike.norm_conj,HalfPhase.unit,HalfPhase.unit,one_mul]

theorem norm_rate (v : ℝ) (z : ℝ × ℝ) : ‖rate v z‖ = |speed z| := by
  rw [rate,norm_mul,modulus,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem derivative (v : ℝ) (z : ℝ × ℝ) :
    HasDerivAt (fun t => changeKernel t z) (rate v z) v := by
  have e : HasDerivAt (fun t => motion t z)
      (motion v z * (↑(angle z) * (-Complex.I))) v := by
    have a : HasDerivAt (fun t => t * angle z) (angle z) v := by
      simpa using (hasDerivAt_id' v).mul_const (angle z)
    exact (a.ofReal_comp.mul_const (-Complex.I)).cexp
  convert (((e.sub_const 1).const_mul (Complex.I / (2*(π:ℂ)))).div_const
    ((z.1-z.2:ℝ):ℂ)) using 1
  · rfl
  rw [rate,speed,angle,divided]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem controlled (v : ℝ) (z : ℝ × ℝ) : ‖changeKernel v z‖ ≤ |speed z| * |v| := by
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (derivative t z).hasDerivWithinAt)
    (fun t _ => (norm_rate t z).le) (mem_univ (0:ℝ)) (mem_univ v)
  simpa [show changeKernel 0 z = 0 by simp [changeKernel,motion],Real.norm_eq_abs] using h

theorem speed_finite : Integrable speed square := by
  rw [square,μ,HalfPhase.region]
  exact OffBandLog.integrable_divided.div_const _

theorem finite (v : ℝ) : Integrable (changeKernel v) square := by
  have m : Measurable (changeKernel v) := by
    have h := OffBandLog.measurable_ell
    unfold changeKernel motion angle
    fun_prop
  exact (speed_finite.abs.mul_const |v|).mono' m.aestronglyMeasurable
    (ae_of_all _ (controlled v))

theorem rate_finite (v : ℝ) : Integrable (rate v) square := by
  have m : Measurable (rate v) := by
    have h := OffBandLog.measurable_ell
    unfold rate motion angle speed divided
    fun_prop
  exact speed_finite.abs.mono' m.aestronglyMeasurable
    (ae_of_all _ fun z => (norm_rate v z).le)

def vector (f g : Dom Γ) (z : ℝ × ℝ) := conj (f z.1) * g z.2

theorem pair {f g : Dom Γ} (a : Test f) (b : Test g) {k : ℝ × ℝ → ℂ}
    (h : Integrable k square) : Integrable (fun z => k z * vector f g z) square := by
  obtain ⟨A,p,s⟩ := a
  obtain ⟨B,_,t⟩ := b
  have m : Measurable (vector f g) :=
    (Complex.continuous_conj.measurable.comp ((Lp.stronglyMeasurable f).measurable.comp
      measurable_fst)).mul ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)
  refine h.mul_bdd (c := A * B) m.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae s,Measure.quasiMeasurePreserving_snd.ae t]
    with z i j
  rw [vector,norm_mul,RCLike.norm_conj]
  exact mul_le_mul i j (norm_nonneg _) p

theorem differentiate {f g : Dom Γ} (a : Test f) (b : Test g) (v : ℝ) :
    HasDerivAt (fun t => ∫ z, changeKernel t z * vector f g z ∂square)
      (∫ z, rate v z * vector f g z ∂square) v := by
  have d := pair a b (rate_finite v)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t z => changeKernel t z * vector f g z)
    (F' := fun t z => rate t z * vector f g z)
    (bound := fun z => ‖rate v z * vector f g z‖) (s := univ) (x₀ := v)
    univ_mem (Eventually.of_forall fun t => (pair a b (finite t)).aestronglyMeasurable)
    (pair a b (finite v)) d.aestronglyMeasurable
    (ae_of_all _ fun z t _ => ?_) d.norm
    (ae_of_all _ fun z t _ => (derivative t z).mul_const (vector f g z))).2
  rw [norm_mul,norm_mul,norm_rate,norm_rate]

theorem twisted (v : ℝ) (f g : Dom Γ) :
    vector (U v f) (U v g) =ᵐ[square] fun z => motion v z * vector f g z := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (HalfPhase.acts v f),
    Measure.quasiMeasurePreserving_snd.ae (HalfPhase.acts v g)] with z i j
  rw [vector,i,j,identity,vector,map_mul]
  ring

end Continuum.HalfKernel
