module

public import Dipolar.FirstExcitation

/-!
# Keeping a quadratic term in the angular minorant

Writing u = 1 + cos x, the first three cosine modes leave the
nonnegative remainder 2 q⁹ u (1 - 2u + 2u²) after reserving a
quadratic term. Its coefficient can be damped away from zero
without introducing any cutoff in the subsequent integration.
-/

@[expose] public section
noncomputable section
open Real Finset Dipolar.GaussianTheta Dipolar.ThetaRemainder
open Dipolar.ThetaMinorant (lower trial tangent)
namespace Dipolar.QuadraticTheta

def curvature (q : ℝ) := 2*q^4*(1-q^5)^8
def cross (q : ℝ) := 4*lower q*curvature q

variable {q : ℝ}

theorem nonnegative (q : ℝ) : 0 ≤ curvature q := by
  unfold curvature
  positivity

theorem damp {z : ℝ} (e : 0 ≤ z) (h : z ≤ 1/6) : (1-z)^8 ≤ 1-4*z := by
  have v : (5:ℝ)/6 ≤ 1-z := by linarith only [h]
  have r : (4:ℝ) ≤ ∑ i ∈ range 8, (1-z)^i := by
    calc
      _ ≤ ∑ i ∈ range 8, ((5:ℝ)/6)^i := by norm_num [sum_range_succ]
      _ ≤ _ := sum_le_sum fun _ _ => pow_le_pow_left₀ (by norm_num) v _
  have w := geom_sum_mul (1-z) 8
  linarith only [w,mul_le_mul_of_nonneg_right r e]

theorem polynomial (h : 0 ≤ q) (b : q ≤ 11/16) {u : ℝ} (p : 0 ≤ u) :
    (q-4*q^4+7*q^9)*u + curvature q*u^2 ≤
      q*u + q^4*(2*u^2 - 4*u) + q^9*(9*u - 12*u^2 + 4*u^3) := by
  have k := damp (pow_nonneg h 5) (show q^5 ≤ 1/6 from
    (pow_le_pow_left₀ h b 5).trans (by norm_num))
  have w := mul_le_mul_of_nonneg_left k (show 0 ≤ 2*q^4*u^2 by positivity)
  have r : 0 ≤ q^9*u*((2*u-1)^2 + 1) := by positivity
  unfold curvature
  linarith only [r,w]

theorem angular (h : 0 ≤ q) (b : q ≤ 11/16) (x : ℝ) :
    (q-4*q^4+7*q^9)*(1+cos x) + curvature q*(1+cos x)^2 ≤
      term q x 1 + term q x 2 + term q x 3 := by
  refine (polynomial h b (u := 1+cos x) (by linarith only [neg_one_le_cos x])).trans_eq ?_
  unfold term
  norm_num only [Nat.cast_ofNat,Nat.cast_one,one_mul,cos_two_mul,cos_three_mul,cos_pi]
  ring

theorem strong {t : ℝ} (p : 0 < t) (e : 0 < lower (exp (-t))) (x : ℝ) :
    2 * (lower (exp (-t)) * (1+cos x) + curvature (exp (-t))*(1+cos x)^2) ≤
    MixedSymbol.difference t x := by
  have b : exp (-t) ≤ 11/16 := le_of_not_gt fun v => e.not_ge (ThetaMinorant.negative v.le)
  have v := (exp_pos (-t)).le
  have a := angular v b x
  have k := (abs_le.mp (bound v b x)).1
  rw [series p,lower]
  linarith only [k,a]

theorem estimate {t : ℝ} (p : 0 < t) (x y : ℝ) :
    tangent (exp (-t)) * MixedSymbol.corner x y +
      cross (exp (-t)) * (MixedSymbol.corner x y * ((1+cos x)+(1+cos y))) ≤
      MixedSymbol.difference t x * MixedSymbol.difference t y := by
  have v (u : ℝ) : 0 ≤ MixedSymbol.difference t u :=
    sub_nonneg.mpr (minimum (exp_pos _) (exp_lt_one_iff.mpr (neg_neg_of_pos p)) u).2
  have k (u : ℝ) : 0 ≤ 1 + cos u := by linarith only [neg_one_le_cos u]
  have a := k x
  have b := k y
  have r := nonnegative (exp (-t))
  have d : 0 ≤ trial (exp (-t)) := by unfold trial; positivity
  rcases le_or_gt (lower (exp (-t))) 0 with l|l
  · have u : tangent (exp (-t)) ≤ 0 := by
      unfold tangent
      linarith only [mul_nonpos_of_nonpos_of_nonneg l d,sq_nonneg (trial (exp (-t)))]
    have w : cross (exp (-t)) ≤ 0 := by
      rw [cross,mul_assoc]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (mul_nonpos_of_nonpos_of_nonneg l r)
    exact le_trans (add_nonpos (mul_nonpos_of_nonpos_of_nonneg u (MixedSymbol.corner_nn _ _))
      (mul_nonpos_of_nonpos_of_nonneg w (mul_nonneg (MixedSymbol.corner_nn _ _) (add_nonneg a b))))
      (mul_nonneg (v _) (v _))
  refine le_trans ?_ (mul_le_mul (strong p l x) (strong p l y) (by positivity) (v x))
  unfold tangent cross MixedSymbol.corner
  linarith only [mul_nonneg (sq_nonneg (lower (exp (-t)) - trial (exp (-t)))) (mul_nonneg a b),
    sq_nonneg (curvature (exp (-t))*(1+cos x)*(1+cos y))]

end Dipolar.QuadraticTheta
