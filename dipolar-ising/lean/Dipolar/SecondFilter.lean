module

public import Dipolar.SecondPolynomial

/-!
# Field multiplier at the second crossing

The product of the two node polynomials differs from its axial
restriction by terms controlled by p and p². This permits use of
the same residual estimates for corners and the field.
-/

@[expose] public section
noncomputable section
open Dipolar.SecondPolynomial

namespace Dipolar.SecondFilter

variable {x y z p : ℝ}

theorem bounds (l : 0 ≤ z) (u : z ≤ 2) :
    F z ^ 2 ≤ 9 ∧ 0 ≤ N z := by
  have a : -(3:ℝ) ≤ F z := by unfold F;nlinarith [sq_nonneg (z-3/4)]
  have b : F z ≤ 3 := by unfold F;nlinarith
  exact ⟨by nlinarith,by unfold N;have := sub_nonneg.mpr u;positivity⟩

theorem estimate (lx : 0 ≤ x) (ux : x ≤ 2) (ly : 0 ≤ y) (uy : y ≤ 2)
    : N x * N y ≤ 8*N (x+y) + 8*(x*y)*F (x+y)^2 +
      32*((x*y)*(5-6*(x+y)+4*(x*y)))^2 := by
  have k : (2-x)*(2-y) ≤ 4 :=
    (mul_le_mul (sub_le_self 2 lx) (sub_le_self 2 ly) (by linarith) (by norm_num)).trans
      (by norm_num)
  let d := (x*y)*(5-6*(x+y)+4*(x*y))
  have a : F x * F y = F (x+y) + d := by unfold F d;ring
  have q : (F x * F y)^2 ≤ 2*F (x+y)^2 + 2*d^2 := by rw [a];nlinarith [sq_nonneg (F (x+y)-d)]
  have s := mul_le_mul_of_nonneg_left q (mul_nonneg (sub_nonneg.mpr ux) (sub_nonneg.mpr uy))
  have t := mul_le_mul_of_nonneg_right k (sq_nonneg d)
  unfold N
  change _ ≤ _ + 32*d^2
  linarith only [s,t]

theorem near (lx : 0 ≤ x) (ux : x ≤ 2) (ly : 0 ≤ y) (uy : y ≤ 2)
    (v : x+y ≤ 1) :
    N x * N y / 6250 ≤ 2/1000*(x*y) + 2/1000*N (x+y) + 14/100*(x*y)^2 := by
  have h := estimate lx ux ly uy
  have u : F (x+y)^2 ≤ 1 := by
    unfold F
    have a : -1 ≤ (1-(x+y))*(1-2*(x+y)) := by nlinarith [sq_nonneg (x+y-3/4)]
    have b : (1-(x+y))*(1-2*(x+y)) ≤ 1 := by nlinarith
    nlinarith
  have d : (5-6*(x+y)+4*(x*y))^2 ≤ 25 := by
    have a : -5 ≤ 5-6*(x+y)+4*(x*y) := by nlinarith
    have b : 5-6*(x+y)+4*(x*y) ≤ 5 := by nlinarith [sq_nonneg (x-y)]
    nlinarith
  rw [mul_pow (x*y)] at h
  linarith only [h,mul_le_mul_of_nonneg_left u (mul_nonneg lx ly),
    mul_le_mul_of_nonneg_left d (sq_nonneg (x*y)),mul_nonneg lx ly,
    (bounds (add_nonneg lx ly) (by linarith)).2,sq_nonneg (x*y)]

theorem strip (lx : 0 ≤ x) (ux : x ≤ 2) (ly : 0 ≤ y) (uy : y ≤ 2)
    (v : x+y ≤ 2) :
    N x * N y / 6250 ≤ 28/100*(x*y) + 2/1000*N (x+y) := by
  have h := estimate lx ux ly uy
  have w := bounds (add_nonneg lx ly) v
  have u : x*y ≤ 1 := by nlinarith [sq_nonneg (x-y)]
  have m := mul_nonneg lx ly
  have a : -7 ≤ 5-6*(x+y)+4*(x*y) := by linarith
  have b : 5-6*(x+y)+4*(x*y) ≤ 7 := by nlinarith [sq_nonneg (x-y)]
  have d : (5-6*(x+y)+4*(x*y))^2 ≤ 49 := by nlinarith
  rw [mul_pow (x*y)] at h
  linarith only [h,mul_le_mul_of_nonneg_left w.1 m,
    mul_le_mul_of_nonneg_left d (sq_nonneg (x*y)),m,w.2,
    (show (x*y)^2 ≤ x*y by nlinarith only [u,m])]

theorem exterior (lx : 0 ≤ x) (ux : x ≤ 2) (ly : 0 ≤ y) (uy : y ≤ 2)
    (v : 2 ≤ x+y) : N x * N y / 6250 ≤ 6/100*(x*y) := by
  have a := mul_le_mul (bounds lx ux).1 (bounds ly uy).1 (sq_nonneg _) (by norm_num)
  have b := mul_le_mul_of_nonneg_left a (mul_nonneg (sub_nonneg.mpr ux) (sub_nonneg.mpr uy))
  unfold N
  linarith only [b,v,mul_nonneg lx ly]

end Dipolar.SecondFilter
