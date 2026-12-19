module

public import Dipolar.EdgeInterpolation

/-!
# The Fourier inequality at the first ordinary stripe crossing

The corner penalty has coefficient 13/20. A quadratic correction on
the left edge makes this smaller coefficient possible. The two contact
frequencies and all coefficients of the final defect terms are exact.
-/

@[expose] public section
noncomputable section
open Real
open Dipolar.AngularProduct Dipolar.FourierSquare Dipolar.EdgeInterpolation

namespace Dipolar.FirstSquare

def q (x y : ℝ) := (cos x + cos y)/2
def corner (x y : ℝ) := (1-coord x)*(1-coord y)
def parity (t : ℝ) := t*(t-1/2)
def target (t u : ℝ) := base + m*t + c*parity t + 13/20 * u*(t+1/4) +
  38/1000 * parity t ^ 2 + 1/1000 * u

theorem curvature : 133/100 < c := EdgeMean.curvature

theorem combination : 46/100 < m - 3/2*c := EdgeMean.combination

theorem above : Moments.threshold < m/2 := by
  linarith only [curvature,combination,StaggerBound.sharp_excess,FirstKernel.first]

variable {t u : ℝ}

theorem left_penalty (a : -1 ≤ t) (b : t ≤ 0) (h : 0 ≤ u) :
    target t (u-t) ≤ base + Moments.D true 1 * chord t + 82/100 * u := by
  have w : parity t ^ 2 ≤ (9/4) * (-t) := by
    rw [parity,mul_pow,mul_comm (9/4:ℝ)]
    exact mul_le_mul (by nlinarith) (by nlinarith) (sq_nonneg _) (by linarith)
  have l : (38/1000)*(9/4) ≤ m - 3/2*c + 3/4*(13/20) - 2*Moments.D true 1 - 1/1000 := by
    linarith only [combination,FirstKernel.first]
  have k : 0 ≤ c - 13/20 - Moments.D true 1 := by linarith only [curvature,FirstKernel.first]
  have z : 0 ≤ 82/100 - 13/20*(t+1/4) - 1/1000 := by linarith only [b]
  have j := mul_nonneg (mul_nonneg (neg_nonneg.mpr b) (by linarith : 0 ≤ t+1)) k
  have e := mul_le_mul_of_nonneg_left l (neg_nonneg.mpr b)
  unfold target chord
  unfold parity at w ⊢
  linarith only [w,e,j,mul_nonneg h z]

theorem right_penalty (a : 0 ≤ t) (b : t ≤ 1) (h : 0 ≤ u) :
    target t u ≤ base + m*t + c*parity t + (9/100)*cubic t + 82/100*u := by
  have f : 0 ≤ 9/100 - 38/1000 * t := by linarith only [b]
  have z : 0 ≤ 82/100 - 13/20*(t+1/4) - 1/1000 := by linarith only [b]
  have k := mul_nonneg (mul_nonneg a (sq_nonneg (t-1/2))) f
  unfold target cubic parity
  linarith only [k,mul_nonneg h z]

theorem range (x y : ℝ) : -1 ≤ q x y ∧ q x y ≤ 1 := by
  unfold q
  constructor <;> linarith [neg_one_le_cos x,neg_one_le_cos y,cos_le_one x,cos_le_one y]

theorem edge_left (x y : ℝ) (b : q x y ≤ 0) : target (q x y) (corner x y) ≤ dipole x y := by
  have a := (range x y).1
  let z := arccos (1+2*q x y)
  have e : cos z = 1+2*q x y := cos_arccos (by linarith) (by linarith)
  have t : coord x + coord y = coord z + coord π := by
    unfold coord
    rw [e,cos_pi,q]
    ring
  have h : gap x y z π = coord x * coord y := by simp [gap,coord]
  have j := mul_nonneg (AngularProduct.range x).1 (AngularProduct.range y).1
  have k := edge t (h.symm ▸ j : 0 ≤ gap x y z π)
  rw [h] at k
  have f : corner x y = coord x * coord y - q x y := by unfold corner coord q; ring
  rw [f]
  exact (left_penalty a b j).trans ((add_le_add (left_mean z a b e) le_rfl).trans k)

theorem edge_right (x y : ℝ) (a : 0 ≤ q x y) : target (q x y) (corner x y) ≤ dipole x y := by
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
  have k := edge t (by rw [h];exact j)
  rw [h] at k
  exact (right_penalty a b j).trans ((add_le_add (right_mean z a b e) le_rfl).trans k)

theorem hermite (x y : ℝ) :
    base + m*q x y + c*parity (q x y) + 13/20 * corner x y*(q x y+1/4) +
      38/1000 * parity (q x y)^2 + 1/1000 * corner x y ≤ dipole x y := by
  rcases le_total (q x y) 0 with a|a
  · exact edge_left x y a
  · exact edge_right x y a

end Dipolar.FirstSquare
