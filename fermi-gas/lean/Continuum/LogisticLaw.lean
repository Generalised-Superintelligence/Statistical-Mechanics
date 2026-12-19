module

public import Continuum.ThresholdRays
public import Continuum.LogisticThreshold
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The logistic distribution as a random threshold

A single mean value estimate covers both the transition region and
the part of the band away from the surface.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
open Continuum.ThresholdOverlap Continuum.ThresholdProfile
namespace Continuum.LogisticLaw

theorem tail (s : ℝ) : survival law 1 s = sigmoid (-s) := by
  have e : step 1 s = (Ioi s).indicator 1 := by
    ext x
    simp [step,Set.indicator]
  rw [survival,e,integral_indicator_one measurableSet_Ioi,mass]

theorem value {δ : ℝ} (p : 0 < δ) (s : ℝ) :
    survival law δ s = (1+exp (s/δ))⁻¹ := by
  rw [scale law p,tail,sigmoid_def,neg_neg]

theorem cap (x : ℝ) : (1+|x|)*density x ≤ 1 := by
  have e : density x ≤ exp (-|x|) := by
    rw [density,← sigmoid_neg]
    rcases le_total 0 x with w|w
    · rw [abs_of_nonneg w]
      exact (mul_le_of_le_one_left (sigmoid_nonneg _) (sigmoid_le_one x)).trans
        ((sigmoid_mul_rexp_neg x).symm.le.trans
          (mul_le_of_le_one_left (exp_pos _).le (sigmoid_le_one _)))
    rw [abs_of_nonpos w,neg_neg]
    have v := sigmoid_mul_rexp_neg (-x)
    rw [neg_neg] at v
    exact (mul_le_of_le_one_right (sigmoid_nonneg _) (sigmoid_le_one _)).trans
      (v.symm.le.trans (mul_le_of_le_one_left (exp_pos _).le (sigmoid_le_one _)))
  refine (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 1+|x|)).trans ?_
  rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _),add_comm]
  exact add_one_le_exp _

theorem difference {a b : ℝ} (h : a < b) :
    |sigmoid b - sigmoid a| ≤ |b-a| ∧
    (0 < a*b → min |a| |b| * |sigmoid b - sigmoid a| ≤ |b-a|) := by
  obtain ⟨x,w,q⟩ := exists_deriv_eq_slope sigmoid h continuous_sigmoid.continuousOn
    differentiable_sigmoid.differentiableOn
  have e : sigmoid b - sigmoid a = density x * (b-a) := by
    rw [deriv_sigmoid] at q
    exact ((eq_div_iff (sub_pos.mpr h).ne').mp q).symm
  rw [e,abs_mul,abs_of_nonneg (positive x)]
  have f := cap x
  have k := positive x
  refine ⟨mul_le_of_le_one_left (abs_nonneg _) (by nlinarith [abs_nonneg x]),?_⟩
  intro p
  have v : min |a| |b| ≤ 1+|x| := by
    rw [mem_Ioo] at w
    rcases mul_pos_iff.mp p with z|z <;> grind
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (abs_nonneg _) ((mul_le_mul_of_nonneg_right v k).trans f)

theorem regular {K : ℝ} (k : 2 ≤ K) : Regular law K := by
  have v (a b : ℝ) : |a-b| ≤ K*|a-b| :=
    le_mul_of_one_le_left (abs_nonneg _) (by linarith)
  refine ⟨by linarith,moments.1,moments.2.trans k,fun a b => ?_,fun a b p => ?_⟩
  · rw [tail,tail,sigmoid_neg,sigmoid_neg,sub_sub_sub_cancel_left]
    rcases lt_trichotomy a b with h|h|h
    · exact (difference h).1.trans (by rw [abs_sub_comm b]; exact v ..)
    · simp [h]
    rw [abs_sub_comm]
    exact (difference h).1.trans (v ..)
  · rw [tail,tail,sigmoid_neg,sigmoid_neg,sub_sub_sub_cancel_left]
    rcases lt_trichotomy a b with h|h|h
    · exact ((difference h).2 p).trans (by rw [abs_sub_comm b]; exact v ..)
    · simp [h]
    rw [abs_sub_comm,min_comm]
    exact ((difference h).2 (by rwa [mul_comm])).trans (v ..)

end Continuum.LogisticLaw
