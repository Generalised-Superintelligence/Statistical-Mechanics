module

public import Dipolar.ThetaRemainder

/-!
# A polynomial lower bound uniform in the angle

Keep the first three cosine modes together. With u = 1 + cos x,
the quadratic contribution of the second mode absorbs the negative
quadratic contribution of the third. For large q the polynomial
becomes negative and the exact Jacobi minimum suffices.
-/

@[expose] public section
noncomputable section
open Real Filter Topology Dipolar.GaussianProduct Dipolar.GaussianTheta
open Dipolar.PlaneKernel
open Dipolar.ThetaRemainder
namespace Dipolar.ThetaMinorant

def lower (q : ℝ) := q - 4*q^4 + 7*q^9 - 20*q^16

variable {q : ℝ}

theorem negative (h : 11/16 ≤ q) : lower q ≤ 0 := by
  obtain ⟨z,p,rfl⟩ := exists_nonneg_add_of_le h
  unfold lower
  linarith only [p,pow_nonneg p 2,pow_nonneg p 3,pow_nonneg p 4,pow_nonneg p 5,
    pow_nonneg p 6,pow_nonneg p 7,pow_nonneg p 8,pow_nonneg p 9,pow_nonneg p 10,
    pow_nonneg p 11,pow_nonneg p 12,pow_nonneg p 13,pow_nonneg p 14,
    pow_nonneg p 15,pow_nonneg p 16]

theorem polynomial (h : 0 ≤ q) (b : q ≤ 11/16) {u : ℝ} (p : 0 ≤ u) :
    (q-4*q^4+7*q^9)*u ≤ q*u + q^4*(2*u^2 - 4*u) + q^9*(9*u - 12*u^2 + 4*u^3) := by
  have x : 12*q^5 ≤ 2 := by
    linarith only [pow_le_pow_left₀ h b 5]
  have y := mul_le_mul_of_nonneg_left x (show 0 ≤ q^4*u^2 by positivity)
  linarith only [y,show 0 ≤ q^9*u^3 by positivity,show 0 ≤ q^9*u by positivity]

theorem first (h : 0 ≤ q) (b : q ≤ 11/16) (x : ℝ) :
    (q-4*q^4+7*q^9)*(1+cos x) ≤ term q x 1 + term q x 2 + term q x 3 := by
  refine (polynomial h b (u := 1+cos x) (by linarith only [neg_one_le_cos x])).trans_eq ?_
  unfold term
  norm_num only [Nat.cast_ofNat,Nat.cast_one,one_mul,cos_two_mul,cos_three_mul,cos_pi]
  ring

theorem angular {t : ℝ} (p : 0 < t) (x : ℝ) :
    2 * lower (exp (-t)) * (1+cos x) ≤ MixedSymbol.difference t x := by
  have v := exp_pos (-t)
  rcases le_total (exp (-t)) (11/16) with b|b
  · have a := first v.le b x
    have k := (abs_le.mp (bound v.le b x)).1
    rw [series p,lower]
    linarith only [k,a]
  exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (negative b)) (by linarith only [neg_one_le_cos x])).trans
    (sub_nonneg.mpr (minimum v (exp_lt_one_iff.mpr (neg_neg_of_pos p)) x).2)

/-- A nonnegative trial polynomial for the square of the minorant. -/
def trial (q : ℝ) := q * (1 - 14/5*q^3 + 15/8*q^6)^2
def tangent (q : ℝ) := 4*(2 * lower q * trial q - trial q^2)

theorem product {x y k l a b : ℝ} (u : 0 ≤ x) (v : 0 ≤ y) (e : 0 ≤ k)
    (f : 0 ≤ l) (z : 0 ≤ b) (m : 2*a*k ≤ x) (n : 2*a*l ≤ y) :
    4*(2*a*b-b^2) * (k*l) ≤ x*y := by
  rcases le_total 0 a with p|p
  · refine le_trans ?_ (mul_le_mul m n (by positivity) u)
    linarith only [mul_nonneg (sq_nonneg (a-b)) (mul_nonneg e f)]
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) p) z).trans (sq_nonneg _))))
    (mul_nonneg e f)) (mul_nonneg u v)

theorem estimate {t : ℝ} (p : 0 < t) (x y : ℝ) :
    density t * tangent (exp (-t)) * MixedSymbol.corner x y ≤ MixedSymbol.integrandSum x y t := by
  have v (u : ℝ) : 0 ≤ MixedSymbol.difference t u :=
    sub_nonneg.mpr (minimum (exp_pos _) (exp_lt_one_iff.mpr (neg_neg_of_pos p)) u).2
  have k (u : ℝ) : 0 ≤ 1 + cos u := by linarith only [neg_one_le_cos u]
  rw [MixedSymbol.factorization p,mul_assoc]
  exact mul_le_mul_of_nonneg_left (product (v x) (v y) (k x) (k y)
    (show 0 ≤ trial (exp (-t)) by unfold trial; positivity) (angular p _) (angular p _))
    (density_nn p)

end Dipolar.ThetaMinorant
