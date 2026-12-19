module

public import Dipolar.SeriesTail

/-!
# Truncated jumps with errors divisible by the squared frequencies

Bounding three independent remainders would leave a constant at
the axes. Here the binomial mixed difference is formed before any
absolute value is taken.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.Frequency Dipolar.SeriesTail

namespace Dipolar.MixedTaylor

def row (x s : ℝ) (j : ℕ) :=
  (-1:ℝ)^j * s^(2*(j+1)) * (x^2)^(j+1) / fact j
def jump (m : ℕ) (x s : ℝ) := ∑ j ∈ range m, row x s j
def radial (x y s : ℝ) := jump 34 x s + jump 34 y s - jump 34 (z x y) s

variable {x y s R : ℝ} {m : ℕ}

theorem expansion (x s : ℝ) : HasSum (row x s) (drop x s) := by
  have e := ((hasSum_nat_add_iff' 1).mpr (Real.hasSum_cos (x*s))).neg
  simp only [sum_range_one,pow_zero,mul_zero,Nat.factorial_zero,Nat.cast_one,div_one,
    one_mul,neg_sub] at e
  refine e.congr_fun ?_
  intro j
  rw [row,fact,mul_pow,pow_mul x,pow_succ (-1:ℝ)]
  ring

theorem absolute (x s : ℝ) (j : ℕ) :
    |row x s j| = s^2*x^2*(s^2*x^2)^j / fact j := by
  have e : row x s j = (-1:ℝ)^j * (s^2*x^2)^(j+1) / fact j := by
    rw [row,mul_pow,pow_mul,mul_assoc]
  rw [e,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (by positivity : 0 ≤ (s^2*x^2)^(j+1)),abs_of_pos (positive j),pow_succ']

theorem ordinary (a : s^2 ≤ 4) (b : s^2*x^2 ≤ R) (t : Safe R m) :
    |drop x s - jump m x s| ≤ eps*x^2 := by
  apply tail t (expansion x s) (sq_nonneg _)
  intro j
  rw [absolute,env,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (positive j).le
  have v := mul_le_mul (mul_le_mul_of_nonneg_right a (sq_nonneg x))
    (pow_le_pow_left₀ (by positivity) b j) (by positivity) (by positivity)
  have e := t.nonnegative
  linarith only [v,show 0 ≤ x^2*j*R^j by positivity]

theorem cross {U V : ℝ} (a : 0 ≤ U) (b : 0 ≤ V) (l : U+V ≤ 100) (j : ℕ) :
    |U^(j+1) + V^(j+1) - (U+V)^(j+1)| ≤ 2*(j:ℝ)*U*V*100^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have w : 0 ≤ U+V := by positivity
    have p := JumpCurve.times (show |U+V| ≤ 100 by rwa [abs_of_nonneg w]) ih
    have e := pow_le_pow_left₀ a (show U ≤ 100 by linarith only [b,l]) j
    have f := pow_le_pow_left₀ b (show V ≤ 100 by linarith only [a,l]) j
    have q := mul_le_mul_of_nonneg_left (add_le_add e f) (mul_nonneg a b)
    rw [show U^(j+1+1) + V^(j+1+1) - (U+V)^(j+1+1) =
      (U+V)*(U^(j+1)+V^(j+1)-(U+V)^(j+1)) - U*V*(U^j+V^j) by ring]
    have t := (abs_of_nonneg (by positivity : 0 ≤ U*V*(U^j+V^j))).le.trans q
    refine (JumpCurve.minus p t).trans ?_
    rw [Nat.cast_succ,pow_succ]
    linarith only [show 0 ≤ U*V*(100:ℝ)^j by positivity]

theorem mixed (p : s^2 ≤ 4) (u : x^2+y^2 ≤ 100) (j : ℕ) :
    |row x s j + row y s j - row (z x y) s j| ≤ 4*(s^2*area x y)*env 400 j := by
  let w := (x^2)^(j+1)+(y^2)^(j+1)-(x^2+y^2)^(j+1)
  have e : row x s j + row y s j - row (z x y) s j =
      (-1:ℝ)^j * (s^2)^(j+1) * w / fact j := by
    unfold w row
    rw [radius,pow_mul]
    ring
  have b : |w| ≤ 2*(j:ℝ)*x^2*y^2*100^j := cross (sq_nonneg _) (sq_nonneg _) u j
  rw [e,abs_div,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (by positivity : 0 ≤ (s^2)^(j+1)),abs_of_pos (positive j),
    env,← mul_div_assoc,pow_succ']
  apply div_le_div_of_nonneg_right _ (positive j).le
  have g := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg s) p j)
    (sq_nonneg s)) b (abs_nonneg _) (by positivity)
  rw [show (400:ℝ) = 4*100 by norm_num,mul_pow]
  unfold area
  linarith only [g,show 0 ≤ s^2*x^2*y^2*(4:ℝ)^j*100^j by positivity,
    show 0 ≤ j*s^2*x^2*y^2*(4:ℝ)^j*100^j by positivity]

theorem joint (p : s^2 ≤ 4) (u : x^2+y^2 ≤ 100) :
    |gap x y s - radial x y s| ≤ eps*(s^2*area x y) := by
  have e := ((expansion x s).add (expansion y s)).sub (expansion (z x y) s)
  have g := tail diagonal e (mul_nonneg (sq_nonneg _) (area_nn _ _)) (mixed p u)
  simpa only [gap,radial,jump,sum_sub_distrib,sum_add_distrib] using g

end Dipolar.MixedTaylor
