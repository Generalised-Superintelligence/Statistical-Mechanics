module

public import Continuum.LogShift
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The logistic change of variables for the reference functional
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open Real (exp log)
open Continuum.EndpointShift (Tails)
open Continuum.ShiftIntegral (coefficient)
open Continuum.SpectrumCount (domain)
open Continuum.LogisticLaw (logit)
open Real (sigmoid)
open Continuum.LogisticLaw (density)
open Continuum.LogShift (reference)
namespace Continuum.LogisticCoordinate

theorem inverse (x : ℝ) : reference (sigmoid x) = -x :=
  congrArg Neg.neg (Real.sigmoid_injective (LogisticLaw.inverse (RenyiMean.interior x)))

theorem image : sigmoid '' Set.univ = Ioo (0:ℝ) 1 := by
  rw [image_univ,Real.range_sigmoid]

theorem jacobian (x : ℝ) (_ : x ∈ (univ : Set ℝ)) :
    HasDerivWithinAt sigmoid (density x) univ x :=
  (Real.hasDerivAt_sigmoid x).hasDerivWithinAt

theorem finite (f : ℝ → ℝ) :
    Integrable f domain ↔ Integrable (fun x => density x * f (sigmoid x)) := by
  have k := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ jacobian
    Real.sigmoid_injective.injOn f
  simp only [image,abs_of_nonneg (LogisticLaw.positive _),smul_eq_mul,integrableOn_univ] at k
  exact k

theorem integral (f : ℝ → ℝ) :
    (∫ t, f t ∂domain) = (∫ x, density x * f (sigmoid x)) := by
  have k := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ jacobian
    Real.sigmoid_injective.injOn f
  simp only [image,abs_of_nonneg (LogisticLaw.positive _),smul_eq_mul,setIntegral_univ] at k
  exact k

theorem transfer (f : ℝ → ℝ) :
    coefficient domain LogShift.density f =
      Complex.ofReal (∫ x, -x * (deriv f (sigmoid x)*density x)) := by
  simp only [coefficient,LogShift.density,← Complex.ofReal_mul,integral_complex_ofReal]
  rw [integral]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [inverse]
  ring

theorem mass : Integrable density ∧ (∫ x, density x) = 1 := by
  have v := integral (fun _ => 1)
  simp [domain] at v
  refine ⟨?_,v.symm⟩
  by_contra k
  rw [integral_undef k] at v
  exact one_ne_zero v

theorem middle : Integrable (fun x => density x * -x) ∧
    (∫ x, density x * -x) = 0 := by
  have i := (finite _).mp LogShift.finite
  have j := (integral reference).symm.trans LogShift.zero
  simp_rw [inverse] at i j
  exact ⟨i,j⟩

theorem decay {α : ℝ} (a : 0 < α) {l : Filter ℝ} (p : Tendsto abs l atTop) :
    Tendsto (fun x => -x * RenyiMean.profile α x) l (𝓝 0) := by
  obtain ⟨δ,b,C,e⟩ := RenyiStrip.test a
  have s := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 b e.rate).comp p).const_mul C
  simp only [Real.rpow_one,Function.comp_apply,mul_zero,neg_mul] at s
  refine squeeze_zero_norm (fun x => ?_) s
  have j := e.decay (x:ℂ) (by simpa using e.width.le)
  rw [RenyiMean.strip,Complex.norm_real,Complex.ofReal_re] at j
  rw [norm_mul,norm_neg,Real.norm_eq_abs,mul_left_comm]
  exact mul_le_mul_of_nonneg_left j (abs_nonneg x)

/-- The continuum coefficient is the integral of the entropy of the
logistic profile. Multiplication by the log odds contributes no boundary
term, including at order one. -/
theorem entropy {α : ℝ} (p : 0 < α) :
    coefficient domain LogShift.density (Renyi.entropy α) =
      Complex.ofReal (Real.pi^2/6*(1+α⁻¹)) := by
  let f := Renyi.entropy α
  let h := RenyiMean.profile α
  let d := fun x => -x * (deriv f (sigmoid x) * density x)
  have c : Integrable (fun t => deriv f t * reference t) domain := by
    have w := LogShift.entropy p
    simp only [LogShift.density,← Complex.ofReal_mul] at w
    exact w.re
  have g : Integrable d := by
    refine ((finite _).mp c).congr (ae_of_all _ fun x => ?_)
    simp only [d,inverse]
    ring
  have y (x : ℝ) : HasDerivAt (fun x => -x*h x) (d x - h x) x := by
    have w : HasDerivAt h (deriv f (sigmoid x)*density x) x :=
      (TestDerivative.entropy (RenyiMean.interior x) α).hasDerivAt.comp x
        (Real.hasDerivAt_sigmoid x)
    have j := (hasDerivAt_id' x).neg.mul w
    exact (show d x - h x = -1*h x + -x * (deriv f (sigmoid x)*density x) by
      unfold d;ring) ▸ j
  obtain ⟨i,w⟩ := RenyiMean.total p
  have e := integral_of_hasDerivAt_of_tendsto y (g.sub' i)
    (decay p tendsto_abs_atBot_atTop) (decay p tendsto_abs_atTop_atTop)
  rw [integral_sub g i,sub_zero,sub_eq_zero] at e
  rw [transfer]
  exact congrArg Complex.ofReal (e.trans w)

end Continuum.LogisticCoordinate
