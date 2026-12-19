module

public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Uniform geometric bounds with an arbitrary ratio

In the tail starting at n the factor rᵏ costs at most rⁿ.
The remaining exponential sum is evaluated at a larger argument.
-/

@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Continuum.TaylorBound

def series (z : ℂ) (n : ℕ) := ∑ m ∈ range n, z^m / (m.factorial:ℂ)

theorem geometric (z : ℂ) {R r : ℝ} (b : ‖z‖ ≤ R) (u : 0 < r) (v : r < 1) (n : ℕ) :
    ‖Complex.exp z - series z n‖ ≤ Real.exp (R/r)*r^n := by
  have p := (norm_nonneg _).trans b
  have q : 0 ≤ R/r := div_nonneg p u.le
  have t : HasSum (fun m : ℕ => ‖z‖^m / (m.factorial:ℝ)) (Real.exp ‖z‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  refine (Complex.norm_exp_sub_sum_le_exp_norm_sub_sum z n).trans ?_
  apply le_of_tendsto (t.tendsto_sum_nat.sub_const _)
  filter_upwards [eventually_ge_atTop n] with j h
  rw [← sum_Ico_eq_sub _ h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg q j) (pow_nonneg u.le n))
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show Ico n j ⊆ range j from
    fun i l => mem_range.mpr (mem_Ico.mp l).2) (fun _ _ _ => by positivity))
  refine Finset.sum_le_sum fun m w => ?_
  have y := pow_le_pow_of_le_one u.le v.le (mem_Ico.mp w).1
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) b m)
    (by positivity : 0 ≤ (m.factorial:ℝ))).trans ?_
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (show R^m = (R/r)^m*r^m by rw [← mul_pow,div_mul_cancel₀ _ u.ne']).le.trans
    (mul_le_mul_of_nonneg_left y (by positivity))

end Continuum.TaylorBound
