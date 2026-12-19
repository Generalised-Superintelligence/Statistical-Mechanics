module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

@[expose] public section

namespace Lattice.WarmCheb

open Polynomial Polynomial.Chebyshev

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem abs_U_eval (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |(U ℝ (n : ℤ)).eval x| ≤ (n : ℝ) + 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Nat.cast_one, U_one, eval_mul, eval_ofNat, eval_X, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  | more n ih₀ ih₁ =>
    push_cast
    rw [U_eq_two_mul_T_add_U, eval_add, eval_mul, eval_ofNat]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [abs_eval_T_real_le_one ((n : ℤ) + 2) hx, ih₀]

theorem T_bound {A : H →L[ℂ] H} (ha : IsSelfAdjoint A) (hn : ‖A‖ ≤ 1) (n : ℕ) :
    ‖Polynomial.aeval A (T ℝ (n : ℤ))‖ ≤ 1 := by
  rw [← cfc_polynomial _ _ ha]
  apply norm_cfc_le zero_le_one
  intro x hx
  rw [Real.norm_eq_abs]
  exact abs_eval_T_real_le_one n
    (by simpa only [Real.norm_eq_abs] using
      (IsometricContinuousFunctionalCalculus.norm_spectrum_le A hx ha).trans hn)

theorem U_bound {A : H →L[ℂ] H} (ha : IsSelfAdjoint A) (hn : ‖A‖ ≤ 1) (n : ℕ) :
    ‖Polynomial.aeval A (U ℝ (n : ℤ))‖ ≤ (n : ℝ) + 1 := by
  rw [← cfc_polynomial _ _ ha]
  apply norm_cfc_le (by positivity)
  intro x hx
  rw [Real.norm_eq_abs]
  exact abs_U_eval n
    (by simpa only [Real.norm_eq_abs] using
      (IsometricContinuousFunctionalCalculus.norm_spectrum_le A hx ha).trans hn)

end Lattice.WarmCheb
