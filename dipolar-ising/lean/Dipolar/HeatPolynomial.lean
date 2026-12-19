module

public import Dipolar.PositiveFilters

/-!
# Reserving a linear term in the heat kernel

The first factor contributes a linear term. At each subsequent step
we keep the portion multiplied by the minimum of the new factor.
After removal of this term all remaining powers of 1 + cos are still
nonnegative. The reserve is uniform in the truncation length.
-/

@[expose] public section
noncomputable section
open Real
open Dipolar.PositiveFilters Dipolar.GaussianProduct Dipolar.GaussianTheta Dipolar.ThetaGap

namespace Dipolar.HeatPolynomial

def base (q : ℝ) : ℕ → ℝ
  | 0 => 2*q
  | n+1 => (1-factor q (n+1))^2 * base q n

def polynomial (q : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => fun u => ((1-factor q n)^2 + 2 * factor q n * u) * polynomial q n u

def tailPoly (q : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | n+1 => fun u => (1-factor q (n+1))^2 * tailPoly q n u +
    2 * factor q (n+1) * polynomial q (n+1) u

variable {q : ℝ}

theorem polynomial_positive (p : 0 < q) (n : ℕ) : Positive (polynomial q n) := by
  induction n with
  | zero => exact .const zero_le_one
  | succ n ih =>
    have e : Positive (fun u => u) := by
      simpa only [mul_one] using Positive.step (Positive.const (show (0:ℝ) ≤ 1 from zero_le_one))
    exact Positive.mul (.add (.const (sq_nonneg _))
      (.scale (mul_nonneg (by norm_num) (factor_pos p n).le) e)) ih

theorem tail_positive (p : 0 < q) (n : ℕ) : Positive (tailPoly q n) := by
  induction n with
  | zero => exact .const le_rfl
  | succ n ih =>
    exact .add (.scale (sq_nonneg _) ih) (.scale (mul_nonneg (by norm_num)
      (factor_pos p _).le) (polynomial_positive p _))

theorem poly_eq (p : 0 < q) (lt : q < 1) (n : ℕ) (x : ℝ) :
    raw q n x = polynomial q n (1+cos x) := by
  induction n with
  | zero => rw [raw_zero,polynomial]
  | succ n ih =>
    rw [product_step p lt,ih,multiplier,polynomial]
    ring

theorem expansion (p : 0 < q) (lt : q < 1) (n : ℕ) (x : ℝ) :
    raw q (n+1) x - raw q (n+1) π =
      (1+cos x) * (base q n + tailPoly q n (1+cos x)) := by
  induction n with
  | zero =>
    rw [product_step p lt,product_step p lt,raw_zero,raw_zero,multiplier,multiplier,cos_pi]
    simp [base,tailPoly,factor]
    ring
  | succ n ih =>
    rw [product_step p lt (n+1) x,product_step p lt (n+1) π,multiplier,multiplier,cos_pi,tailPoly,base]
    simp only [← poly_eq p lt]
    linear_combination (1-factor q (n+1))^2 * ih

theorem positive_base (p : 0 < q) (n : ℕ) : 0 ≤ base q n := by
  induction n with
  | zero => rw [base]; positivity
  | succ n ih => rw [base]; exact mul_nonneg (sq_nonneg _) ih

theorem reserve (p : 0 < q) (small : q ≤ 3/8) (n : ℕ) :
    (1-4*tail q n) * (2*q/(1+q^2) * coeff q (n+1) 0) ≤ base q n := by
  have lt : q < 1 := by linarith
  have a : 0 ≤ 2*q/(1+q^2) := by positivity
  induction n with
  | zero =>
    norm_num [coeff,base,tail,factor]
    field_simp
    linarith
  | succ n ih =>
    have e : tail q (n+1) = tail q n + factor q (n+1) := Finset.sum_range_succ _ _
    have nn : 0 ≤ 1-4*tail q (n+1) := by linarith only [(tail_bound p small (n+1)).2]
    rw [base]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sq_nonneg _))
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (central_growth p lt (n+1)) a) nn).trans ?_
    have r := mul_le_mul_of_nonneg_right
      (loss (tail q n) (factor q (n+1)) (tail_bound p small n).1 (factor_pos p _).le)
      (mul_nonneg a (central p (n+1)).le)
    rw [e]
    linarith only [r]

theorem lower_base (p : 0 < q) (small : q ≤ 3/8) (n : ℕ) :
    (5/4:ℝ)*q ≤ base q n / coeff q (n+1) 0 := by
  have h : 5/4 * q ≤ (1 - 4 * tail q n) * (2*q/(1+q^2)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    have u : 5/4 * (1+q^2) ≤ (1-4*tail q n)*2 := by
      linarith only [pow_le_pow_left₀ p.le small 2,(tail_bound p small n).2]
    linarith only [mul_le_mul_of_nonneg_right u p.le]
  rw [le_div_iff₀ (central p _)]
  refine (mul_le_mul_of_nonneg_right h (central p _).le).trans ?_
  rw [mul_assoc]
  exact reserve p small n

theorem remove (p : 0 < q) (lt : q < 1) (n : ℕ) {d : ℝ}
    (h : d ≤ base q n / coeff q (n+1) 0) :
    ∃ f, Positive f ∧ ∀ x, stage q (n+1) x - stage q (n+1) π =
      (1+cos x) * (d + f (1+cos x)) := by
  refine ⟨fun u => (base q n / coeff q (n+1) 0 - d) +
    (coeff q (n+1) 0)⁻¹ * tailPoly q n u,
    .add (.const (sub_nonneg.mpr h)) (.scale (inv_nonneg.mpr (central p _).le) (tail_positive p n)),
    fun x => ?_⟩
  rw [stage,stage,← sub_div,expansion p lt]
  ring

def reduced (q : ℝ) (n : ℕ) (u : ℝ) :=
  (polynomial q (n+1) u - polynomial q (n+1) 0) / coeff q (n+1) 0

theorem reduced_eq (p : 0 < q) (lt : q < 1) (n : ℕ) (x : ℝ) :
    reduced q n (1+cos x) = stage q (n+1) x - stage q (n+1) π := by
  simp only [stage,poly_eq p lt,cos_pi,add_neg_cancel,reduced,sub_div]

theorem stage_bound (p : 0 < q) (lt : q < 1) (n : ℕ) (x : ℝ) :
    ‖stage q n x‖ ≤ ∑' k, gaussian q k := by
  have e : stage q n x = ∑' k : ℤ, normalized q n k * cos (k*x) := by
    rw [stage,raw,← tsum_div_const]
    refine tsum_congr fun k => ?_
    rw [normalized,div_mul_eq_mul_div]
  have s := gaussian_sum p lt
  have b (k : ℤ) : ‖normalized q n k * cos (k*x)‖ ≤ gaussian q k := by
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (majorant p lt n k)
  rw [e]
  have r := (s.of_norm_bounded b).norm
  exact (norm_tsum_le_tsum_norm r).trans (r.tsum_le_tsum b s)

end Dipolar.HeatPolynomial
