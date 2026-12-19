module
public import Lattice.FlowEstimateCore
public import Lattice.FlowConjugate
public import Mathlib.Analysis.SpecialFunctions.Exponential
@[expose] public section
noncomputable section
open NormedSpace
namespace Lattice.FlowEstimate

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem pow_norm_bound (h1 : ‖(1 : A)‖ ≤ 1) (a : A) (n : ℕ) :
    ‖a^n‖ ≤ ‖a‖^n := by
  cases n with
  | zero => simpa using h1
  | succ n => exact norm_pow_le' a (Nat.succ_pos n)

theorem exp_norm_bound (h1 : ‖(1 : A)‖ ≤ 1) (a : A) :
    ‖exp a‖ ≤ Real.exp ‖a‖ := by
  rw [← (exp_series_hasSum_exp' (𝕂 := ℝ) a).tsum_eq,
    Real.exp_eq_exp_ℝ, ← (exp_series_hasSum_exp' (𝕂 := ℝ) ‖a‖).tsum_eq]
  refine (norm_tsum_le_tsum_norm (norm_expSeries_summable' (𝕂 := ℝ) a)).trans ?_
  apply Summable.tsum_le_tsum _ (norm_expSeries_summable' (𝕂 := ℝ) a)
    (expSeries_summable' (𝕂 := ℝ) ‖a‖)
  intro n
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (↑(Nat.factorial n) : ℝ)⁻¹), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (pow_norm_bound h1 a n) (by positivity)

end Lattice.FlowEstimate
