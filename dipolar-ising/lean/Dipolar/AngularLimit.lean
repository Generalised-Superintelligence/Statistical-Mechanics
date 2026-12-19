module

public import Dipolar.AngularEvaluation

/-!
# The directional gap for the infinite Gaussian product
-/

@[expose] public section
noncomputable section
open Real Filter Topology
open Dipolar.GaussianProduct Dipolar.GaussianTheta
open Dipolar.SecondPolynomial (X)
open Dipolar.AngularTable
open Dipolar.AngularRounding Dipolar.AngularEvaluation
namespace Dipolar.AngularLimit

theorem advance {a b c d e g j r s w u v f h : ℝ}
    (pa : 0 ≤ a) (pb : 0 ≤ b) (pe : 0 ≤ e) (pg : 0 ≤ g) (pj : 0 ≤ j)
    (pw : 0 ≤ w) (pr : 0 ≤ r)
    (E : j * e ≤ u) (G : j * (g * w) ≤ v-u)
    (C : c ≤ e * a) (D : d ≤ e * b + g * a)
    (A : r * a ≤ s) (H : r * b * w ≤ h-s) (F : f = j*r) :
    f * c ≤ u*s ∧ f * d * w ≤ v*h-u*s := by
  have hp := mul_nonneg pj pe
  have hq := mul_nonneg pj (mul_nonneg pg pw)
  have l := mul_le_mul E A (mul_nonneg pr pa) (hp.trans E)
  have m := mul_le_mul (E.trans (sub_nonneg.mp (hq.trans G))) H
    (mul_nonneg (mul_nonneg pr pb) pw) ((hp.trans E).trans (sub_nonneg.mp (hq.trans G)))
  have n := mul_le_mul G A (mul_nonneg pr pa) (hq.trans G)
  rw [F]
  constructor
  · linear_combination l + j*r*C
  · linear_combination m + n + j*r*w*D

variable {q x y z t : ℝ} {i : ℕ}

theorem next (i k : ℕ) (ht : 0 ≤ t) (p : 0 < q) (l : q < 1) (m : (i:ℝ)/N ≤ q) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ AngularRatio.ratio (factor q k) ∧
      column i (min (k+1) L) t ≤ AngularRatio.edge u t * column i (min k L) t ∧
      derivative i (min (k+1) L) t ≤ AngularRatio.edge u t * derivative i (min k L) t +
        u^2 * column i (min k L) t := by
  rcases lt_or_ge k L with h|h
  · rw [min_eq_left h,min_eq_left h.le]
    exact ⟨digit i k,by unfold digit;positivity,AngularRounding.round i k m p l,step i k ht⟩
  · rw [min_eq_right (by omega : L ≤ k+1),min_eq_right h]
    exact ⟨0,le_rfl,(AngularRatio.bounds (factor_pos p _).le).1,
      by simp [AngularRatio.edge,AngularRatio.base,AngularRatio.slope]⟩

theorem lower (p : 0 < q) (l : q < 1) (m : (i:ℝ)/N ≤ q)
    (r : X z = X x + X y) (a : t = 5/4-X z) (b : 0 ≤ t) (k : ℕ) :
    raw q k (π/2)^2 * column i (min k L) t ≤ raw q k z * raw q k 0 ∧
    raw q k (π/2)^2 * derivative i (min k L) t * (X x * X y) ≤
      raw q k x * raw q k y - raw q k z * raw q k 0 := by
  induction k with
  | zero => simp [raw_zero,column,derivative,value,stages,AngularTable.one,AngularTable.zero]
  | succ k ih =>
    obtain ⟨u,hu,hv,c,d⟩ := next i k b p l m
    obtain ⟨e,g⟩ := AngularRatio.compare hu hv (factor_pos p _).le a b r
    obtain ⟨pa,pb⟩ := nonnegative i (min k L) b
    have f := le_trans zero_le_one (AngularRatio.unit hu
      (hv.trans (AngularRatio.bounds (factor_pos p k).le).2) b)
    have w := mul_nonneg (SecondPolynomial.range x).1 (SecondPolynomial.range y).1
    have j := advance pa pb f (sq_nonneg _) (sq_nonneg _) w (sq_nonneg _) e g c d
      ih.1 ih.2 (f := raw q (k+1) (π/2)^2) (by rw [product_step p l,mul_pow])
    have scale (u v : ℝ) :
        raw q (k+1) u * raw q (k+1) v =
          multiplier (factor q k) u * multiplier (factor q k) v * (raw q k u * raw q k v) := by
      rw [product_step p l,product_step p l];ring
    rw [scale z 0,scale x y]
    exact j

theorem gaussian (p : 0 < q) (l : q < 1) (m : (i:ℝ)/N ≤ q)
    (r : X z = X x + X y) (a : t = 5/4-X z) (b : 0 ≤ t) :
    theta q (π/2)^2 * derivative i L t * (X x * X y) ≤
      theta q x * theta q y - theta q z * theta q 0 := by
  refine le_of_tendsto_of_tendsto
    ((((converges p l (π/2)).pow 2).mul_const _).mul_const _)
    (((converges p l x).mul (converges p l y)).sub
      ((converges p l z).mul (converges p l 0))) ?_
  filter_upwards [eventually_ge_atTop L] with k hk
  have h := (lower p l m r a b k).2
  rw [min_eq_right hk] at h
  simp only [stage,div_pow,div_mul_div_comm,← sq,← sub_div]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

end Dipolar.AngularLimit
