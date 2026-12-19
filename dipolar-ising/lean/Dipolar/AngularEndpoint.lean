module

public import Dipolar.AngularRounding

/-!
# Monotonicity at a quarter turn and an alternating lower bound
-/

@[expose] public section
noncomputable section
open Real Filter Topology
open Dipolar.GaussianProduct Dipolar.GaussianTheta
open Dipolar.SecondPolynomial (X)
open Dipolar.AngularTable
open Dipolar.AngularRounding
namespace Dipolar.AngularEndpoint

variable {q r : ℝ}

theorem factor_mono (p : 0 < q) (h : q ≤ r) (n : ℕ) : factor q n ≤ factor r n := by
  rw [power,power]
  exact pow_le_pow_left₀ p.le h _

theorem coeff_mono (p : 0 < q) (h : q ≤ r) (n : ℕ) (k : ℤ) :
    coeff q n k ≤ coeff r n k := by
  induction n generalizing k with
  | zero => simp [coeff]
  | succ n ih =>
    have f := factor_mono p h n
    have a := coeff_nonnegative p n
    rw [coeff,coeff]
    exact add_le_add (mul_le_mul (add_le_add le_rfl (pow_le_pow_left₀ (factor_pos p n).le f _))
      (ih k) (a k) (by positivity))
      (mul_le_mul f (add_le_add (ih _) (ih _)) (add_nonneg (a _) (a _))
        (factor_pos (p.trans_le h) n).le)

theorem raw_decreasing (p : 0 < q) (h : q ≤ r) (l : r < 1) (n : ℕ) :
    raw r n π ≤ raw q n π := by
  have k := h.trans_lt l
  have j := p.trans_le h
  induction n with
  | zero => simp [raw_zero]
  | succ n ih =>
    rw [product_step j l,product_step p k,AngularProduct.bottom,AngularProduct.bottom]
    exact mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr (factor_lt j l n).le)
      (sub_le_sub_left (factor_mono p h n) _) _) ih (finite_minimum j l n π).1 (sq_nonneg _)

theorem decreasing (p : 0 < q) (h : q ≤ r) (l : r < 1) : theta r π ≤ theta q π := by
  have k := h.trans_lt l
  have j := p.trans_le h
  exact le_of_tendsto_of_tendsto (converges j l π) (converges p k π)
    (Eventually.of_forall fun n => div_le_div₀ (finite_minimum p k n π).1
      (raw_decreasing p h l n) (central p n) (coeff_mono p h n 0))

theorem polynomial (j : ℕ) :
    (alt j:ℝ)/(N:ℝ)^100 ≤ max 0 (EdgeMinorant.approx (((j:ℝ)/N)^4)) := by
  unfold alt
  by_cases h : 2*(j^4*N^96+j^36*N^64+j^100) ≤ N^100+2*(j^16*N^84+j^64*N^36)
  · apply le_max_of_le_right
    rw [Nat.cast_sub h,EdgeMinorant.approx]
    push_cast
    have := mesh
    apply le_of_eq
    field_simp
    ring
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero,zero_div]
    exact le_max_left _ _

theorem quarter (j : ℕ) (p : 0 < q) (h : q ≤ (j:ℝ)/N) (l : (j:ℝ)/N < 1) :
    (alt j:ℝ)/(N:ℝ)^100 ≤ theta q (π/2) := by
  have a : 0 < ((j:ℝ)/N)^4 := pow_pos (p.trans_le h) _
  have b : ((j:ℝ)/N)^4 < 1 := pow_lt_one₀ (p.trans_le h).le l (by decide)
  rw [QuarterEdge.quarter p (h.trans_lt l)]
  exact (polynomial j).trans ((max_le (minimum a b π).1 (EdgeMinorant.alternating a b)).trans
    (decreasing (pow_pos p _) (pow_le_pow_left₀ p.le h _) b))

end Dipolar.AngularEndpoint
