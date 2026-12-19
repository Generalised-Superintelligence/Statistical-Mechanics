module

public import Dipolar.SharpEdge

/-!
# The strengthened inequality at the first ordinary crossing

The mixed term has coefficient 3/5 after the triangle term has
been set aside. On the negative edge the constraint is affine
after removing a factor of minus the mean cosine.
-/

@[expose] public section
noncomputable section
open Real
open Dipolar.AngularProduct Dipolar.FourierSquare Dipolar.EdgeInterpolation
open Dipolar.FirstSquare (q corner parity range)
namespace Dipolar.OrdinarySymbol

def minorant (t u : ℝ) :=
  base + m*t + c*parity t + 13/10 * u*(t+1/4) + 3/5 * u

variable {t u : ℝ}

theorem left_penalty (a : -1 ≤ t) (b : t ≤ 0) (h : 0 ≤ u) :
    minorant t (u-t) ≤ base + 857/1000*t + 55/1000*(t*(t+1)) +
      (834/1000 + 134/1000 * (1+t))*u := by
  have p : 0 ≤ m - c/2 - 1837/1000 := by
    linarith only [SharpEdge.curvature,SharpEdge.combination]
  have k : 0 ≤ m - 3/2*c - 482/1000 := by
    linarith only [SharpEdge.combination]
  have l : 0 ≤ 834/1000 + 134/1000*(1+t) - 13/10*(t+1/4) - 3/5 := by linarith only [b]
  unfold minorant parity
  linarith only [mul_nonneg l h,mul_nonneg (sq_nonneg t) k,
    mul_nonneg (mul_nonneg (neg_nonneg.mpr b) (by linarith only [a] : 0 ≤ 1+t)) p]

theorem right_penalty (a : 0 ≤ t) (h : 0 ≤ u) :
    minorant t u ≤ base + m*t + c*(t*(t-1/2)) + 9/100*cubic t +
      (114/100 + 78/100*t + 319/1000*t^2)*u := by
  have l : 0 ≤ 114/100 + 78/100*t + 319/1000*t^2 - 13/10*(t+1/4) - 3/5 := by
    linarith only [sq_nonneg (319*t-260)]
  have r : 0 ≤ cubic t := by unfold cubic; positivity
  unfold minorant parity
  linarith only [r,mul_nonneg l h]

theorem edge_left (x y : ℝ) (b : q x y ≤ 0) : minorant (q x y) (corner x y) ≤ dipole x y := by
  have a := (range x y).1
  let z := arccos (1+2*q x y)
  have e : cos z = 1+2*q x y := cos_arccos (by linarith) (by linarith)
  have t : coord x + coord y = coord z + coord π := by
    unfold coord
    rw [e,cos_pi,q]
    ring
  have h : gap x y z π = coord x * coord y := by simp [gap,coord]
  have j := mul_nonneg (AngularProduct.range x).1 (AngularProduct.range y).1
  have k := AngularMoments.left t (h.symm ▸ j : 0 ≤ gap x y z π)
  have p : coord z = 1 + q x y := by rw [coord,e]; ring
  rw [h,p] at k
  have f : corner x y = coord x * coord y - q x y := by unfold corner coord q; ring
  rw [f]
  exact (left_penalty a b j).trans ((add_le_add (SharpEdge.left z a b e) le_rfl).trans k)

theorem edge_right (x y : ℝ) (a : 0 ≤ q x y) : minorant (q x y) (corner x y) ≤ dipole x y := by
  have b := (range x y).2
  let z := arccos (2*q x y-1)
  have e : cos z = 2*q x y-1 := cos_arccos (by linarith) (by linarith)
  have t : coord x + coord y = coord z + coord 0 := by
    unfold coord
    rw [e,cos_zero,q]
    ring
  have h : gap x y z 0 = corner x y := by
    unfold gap corner coord
    rw [cos_zero,e,q]
    ring
  have j := mul_nonneg (sub_nonneg.mpr (AngularProduct.range x).2)
    (sub_nonneg.mpr (AngularProduct.range y).2)
  have k := AngularMoments.right t (by rw [h];exact j)
  have p : coord z = q x y := by rw [coord,e]; ring
  rw [h,p] at k
  exact (right_penalty a j).trans ((add_le_add (right_mean z a b e) le_rfl).trans k)

theorem residual (x y : ℝ) :
    base + m*q x y + c*parity (q x y) + 13/10 * corner x y*(q x y+1/4) +
      3/5 * corner x y ≤ dipole x y := by
  rcases le_total (q x y) 0 with a|a
  · exact edge_left x y a
  exact edge_right x y a

end Dipolar.OrdinarySymbol
