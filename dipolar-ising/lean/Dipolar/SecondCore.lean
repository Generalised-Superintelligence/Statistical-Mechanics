module

public import Dipolar.AngularQuadrature

/-!
# The mixed term near the origin at the second crossing
-/

@[expose] public section
noncomputable section
open Real Dipolar.SecondPolynomial Dipolar.SecondData
open Dipolar.SecondCentral
open Dipolar.AngularQuadrature (poly)
namespace Dipolar.SecondCore

def price (z : ℝ) := A z + poly (5/4-z) - 738/1000
def gain (z : ℝ) := B z + 14/100
def axial (z : ℝ) := 35/1000 + 3/100*(1/2-z)

variable {z p a b c : ℝ}

theorem positive (l : 0 ≤ z) (u : z ≤ 1) : 0 < gain z :=
  add_pos (leading l u).2 (by norm_num)

theorem discriminant (l : 0 ≤ z) (u : z ≤ 1/2) :
    (8/5:ℝ)^2 ≤ 32 * gain z * axial z * (2-z) := by
  have r : 0 ≤ 1-2*z := by linarith
  have e : 32 * gain z * axial z * (2-z) - (8/5)^2 =
      (18320*(1-2*z)^4 + 54004*(2*z)*(1-2*z)^3 + 55506*(2*z)^2*(1-2*z)^2 +
        22580*(2*z)^3*(1-2*z) + 2668*(2*z)^4)/3125 := by
    unfold gain B axial;ring
  rw [← sub_nonneg,e]
  positivity

theorem linear (l : 0 ≤ z) (u : z ≤ 1/2) : 0 ≤ price z + 8/5*V z := by
  have r : 0 ≤ 1-2*z := by linarith
  have e : price z + 8/5*V z =
      (14519*(1-2*z)^4 + 125484*(2*z)*(1-2*z)^3 + 156722*(2*z)^2*(1-2*z)^2 +
        48444*(2*z)^3*(1-2*z) + 4527*(2*z)^4)/640000 := by
    unfold price A poly V;ring
  rw [e]
  positivity

theorem outer (l : 1/2 ≤ z) (u : z ≤ 1) : 0 ≤ price z := by
  have r : 0 ≤ 2-2*z := by linarith
  have t : 0 ≤ 2*z-1 := by linarith
  have e : price z =
      (4527*(2-2*z)^4 + 243772*(2*z-1)*(2-2*z)^3 + 486706*(2*z-1)^2*(2-2*z)^2 +
        320940*(2*z-1)^3*(2-2*z) + 75319*(2*z-1)^4)/640000 := by
    unfold price A poly;ring
  rw [e]
  positivity

theorem comparison (g : Valid a b c) (l : 0 ≤ z) (u : z ≤ 1) (e : 0 ≤ p) :
    price z + gain z * p ≤ G a b c z p + poly (5/4-z) - 45/100 := by
  unfold price gain
  linarith only [SecondCentral.bound g l u e]

theorem small (g : Valid a b c) (l : 0 ≤ z) (u : z ≤ 1/2) (e : 0 ≤ p) :
    45/100*p ≤ axial z * N z + (G a b c z p + poly (5/4-z))*p := by
  have t := positive l (by linarith : z ≤ 1)
  have r : N z = 8*(2-z)*V z ^ 2 := by unfold N F V;ring
  have q : 8/5*V z*p ≤ axial z * N z + gain z*p^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*gain z by positivity)
    rw [r]
    linarith only [sq_nonneg (2*gain z*p-8/5*V z),
      mul_le_mul_of_nonneg_right (discriminant l u) (sq_nonneg (V z))]
  linarith only [q,mul_nonneg (linear l u) e,
    mul_le_mul_of_nonneg_right (comparison g l (by linarith) e) e]

theorem middle (g : Valid a b c) (l : 1/2 ≤ z) (u : z ≤ 1) (e : 0 ≤ p) :
    45/100*p ≤ (G a b c z p + poly (5/4-z))*p := by
  have r := positive (by linarith) u
  have k := (add_nonneg (outer l u) (mul_nonneg r.le e)).trans (comparison g (by linarith) u e)
  linarith only [mul_le_mul_of_nonneg_right k e]

end Dipolar.SecondCore
