module

public import Dipolar.SecondPolynomial

/-!
# The two outer regions at the second crossing

Bernstein expansion in the sum of the two cosine deficits leaves
low-degree polynomials in their product. For z above two the natural
product is that of the two complementary deficits. Both estimates
hold for every nonnegative value of the product.
-/

@[expose] public section
noncomputable section
open Dipolar.SecondPolynomial Dipolar.SecondData

namespace Dipolar.SecondOuter

variable {z p a b c d t q : ℝ}

theorem strip (h : Valid a b c) (l : 1 ≤ z) (u : z ≤ 2) (e : 0 ≤ p) :
    1/10 ≤ G a b c z p := by
  have v : 0 ≤ 2-z := sub_nonneg.mpr u
  have w : 0 ≤ z-1 := sub_nonneg.mpr l
  have r := mul_le_mul_of_nonneg_right h.b_min e
  have m := mul_le_mul_of_nonneg_right h.c_min e
  have n := mul_le_mul_of_nonneg_right h.c_max e
  have s := mul_le_mul_of_nonneg_right h.c_min (sq_nonneg p)
  have c₀ : 0 ≤ 4*a+4*b*p-6*b+32*c*p^2+28*c*p-24*c-1/10 := by
    linarith only [h.a_min,h.b_max,h.c_max,r,m,s,e,sq_nonneg p]
  have c₁ : 0 ≤ 12*a+12*b*p-18*b+96*c*p^2+20*c*p-64*c-3/10 := by
    linarith only [h.a_min,h.b_max,h.c_max,r,m,s,e,sq_nonneg p]
  have c₂ : 0 ≤ 12*a+12*b*p-22*b+96*c*p^2-60*c*p-56*c-3/10 := by
    linarith only [h.a_min,h.b_max,h.c_max,r,n,s,e,sq_nonneg p,sq_nonneg (p-1/6)]
  have c₃ : 0 ≤ 4*a+4*b*p-10*b+32*c*p^2-52*c*p+16*c-1/10 := by
    linarith only [h.a_min,h.b_max,h.c_min,r,n,s,e,sq_nonneg p,sq_nonneg (p-2/3)]
  unfold G
  linear_combination (2-z)^3 * c₀ + (2-z)^2*(z-1) * c₁ +
    (2-z)*(z-1)^2 * c₂ + (z-1)^3 * c₃

set_option maxHeartbeats 1000000 in
theorem exterior (h : Valid a b c) (g : 18/10 ≤ d)
    (l : 0 ≤ t) (u : t ≤ 2) (e : 0 ≤ q) :
    77/100*t + 6/100*q ≤ far d a b c t q := by
  have r := mul_le_mul_of_nonneg_right h.a_min e
  have s := mul_le_mul_of_nonneg_right h.b_max e
  have w := mul_le_mul_of_nonneg_right h.b_min (sq_nonneg q)
  have j := mul_le_mul_of_nonneg_right h.c_max e
  have k := mul_le_mul_of_nonneg_right h.c_min (sq_nonneg q)
  have n := mul_le_mul_of_nonneg_right h.c_max (sq_nonneg q)
  have m := mul_le_mul_of_nonneg_right h.c_min (pow_nonneg e 3)
  have a₀ : 0 ≤ 4*a+4*b*q-10*b+32*c*q^2-52*c*q+16*c-6/100 := by
    linarith only [h.a_min,h.b_max,h.c_min,mul_le_mul_of_nonneg_right h.b_min e,
      j,k,sq_nonneg (q-2/3),e,sq_nonneg q]
  have a₁ : 0 ≤ 2*(8*a*q+4*a+8*b*q^2-12*b*q-11*b+64*c*q^3-8*c*q^2-72*c*q+
      16*c+d)-154/100-24/100*q := by
    linarith only [g,h.a_min,h.b_max,h.c_min,r,s,w,j,n,m,e,sq_nonneg q,
      pow_nonneg e 3,sq_nonneg (q-1)]
  have a₂ : 0 ≤ 2*(12*a*q+8*a+12*b*q^2-14*b*q-9*b+96*c*q^3+100*c*q^2-72*c*q-
      32*c+3*d)-462/100-36/100*q := by
    linarith only [g,h.a_min,h.b_max,h.c_max,r,s,w,j,k,m,e,sq_nonneg q,pow_nonneg e 3]
  have a₃ : 0 ≤ 2*(8*a*q+4*a+8*b*q^2-12*b*q-b+64*c*q^3+120*c*q^2-24*c*q+
      16*c+3*d)-462/100-24/100*q := by
    linarith only [g,h.a_min,h.b_max,h.c_min,r,s,w,j,k,m,e,sq_nonneg q,pow_nonneg e 3]
  have a₄ : 0 ≤ 2*(2*a*q+2*b*q^2-5*b*q-3*b+16*c*q^3+38*c*q^2-32*c*q+d)-
      154/100-6/100*q := by
    linarith only [g,h.b_max,r,s,w,j,k,m,e,sq_nonneg q,pow_nonneg e 3,sq_nonneg (q-1/2)]
  have v : 0 ≤ 1-t/2 := by linarith
  unfold far
  linear_combination q*(1-t/2)^4 * a₀ + t/2*(1-t/2)^3 * a₁ +
    (t/2)^2*(1-t/2)^2 * a₂ + (t/2)^3*(1-t/2) * a₃ + (t/2)^4 * a₄

end Dipolar.SecondOuter
