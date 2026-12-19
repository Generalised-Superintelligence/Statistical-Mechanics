module

public import Dipolar.SecondSquare

/-!
# Sharp prices away from the origin
-/

@[expose] public section
noncomputable section
open Real Dipolar.SecondPolynomial Dipolar.SecondData
namespace Dipolar.SecondBorder

variable {z p a b c d t q : ℝ}

theorem lower (h : Valid a b c) (l : 5/4 ≤ z) (u : z ≤ 3/2) (e : 0 ≤ p) :
    4/25 ≤ G a b c z p := by
  have v : 0 ≤ 6-4*z := by linarith
  have w : 0 ≤ 4*z-5 := by linarith
  have r := mul_le_mul_of_nonneg_right h.b_min e
  have m := mul_le_mul_of_nonneg_right h.c_min e
  have n := mul_le_mul_of_nonneg_right h.c_max e
  have s := mul_le_mul_of_nonneg_right h.c_min (sq_nonneg p)
  have c₀ : 0 ≤ 4*a+4*b*p-25*b/4+32*c*p^2+11*c*p-43*c/2-4/25 := by
    linarith only [h.a_min,h.b_max,h.c_max,r,m,s,e,sq_nonneg p]
  have c₁ : 0 ≤ 12*a+12*b*p-77*b/4+96*c*p^2+15*c*p-61*c-12/25 := by
    linarith only [h.a_min,h.b_max,h.c_max,r,m,s,e,sq_nonneg p]
  have c₂ : 0 ≤ 12*a+12*b*p-20*b+96*c*p^2-4*c*p-56*c-12/25 := by
    linarith only [h.a_min,h.b_max,h.c_max,r,n,s,e,sq_nonneg p]
  have c₃ : 0 ≤ 4*a+4*b*p-7*b+32*c*p^2-8*c*p-16*c-4/25 := by
    linarith only [h.a_min,h.b_max,h.c_max,r,n,s,e,sq_nonneg p]
  unfold G
  linear_combination (6-4*z)^3 * c₀ + (6-4*z)^2*(4*z-5) * c₁ +
    (6-4*z)*(4*z-5)^2 * c₂ + (4*z-5)^3 * c₃

theorem upper (h : Valid a b c) (l : 3/2 ≤ z) (u : z ≤ 2) (e : 0 ≤ p) :
    49/200 ≤ G a b c z p := by
  have v : 0 ≤ 4-2*z := by linarith
  have w : 0 ≤ 2*z-3 := by linarith
  have r := mul_le_mul_of_nonneg_right h.b_min e
  have n := mul_le_mul_of_nonneg_right h.c_max e
  have s := mul_le_mul_of_nonneg_right h.c_min (sq_nonneg p)
  have c₀ : 0 ≤ 4*a+4*b*p-7*b+32*c*p^2-8*c*p-16*c-49/200 := by
    linarith only [h.a_min,h.b_max,h.c_max,r,n,s,e,sq_nonneg p]
  have c₁ : 0 ≤ 12*a+12*b*p-23*b+96*c*p^2-64*c*p-32*c-147/200 := by
    linarith only [h.a_min,h.b_max,h.c_max,r,n,s,e,sq_nonneg p,sq_nonneg (p-1/5)]
  have c₂ : 0 ≤ 12*a+12*b*p-26*b+96*c*p^2-108*c*p-4*c-147/200 := by
    linarith only [h.a_min,h.b_max,h.c_max,r,n,s,e,sq_nonneg p,sq_nonneg (p-2/5)]
  have c₃ : 0 ≤ 4*a+4*b*p-10*b+32*c*p^2-52*c*p+16*c-49/200 := by
    linarith only [h.a_min,h.b_max,h.c_min,r,n,s,e,sq_nonneg p,sq_nonneg (p-2/3)]
  unfold G
  linear_combination (4-2*z)^3 * c₀ + (4-2*z)^2*(2*z-3) * c₁ +
    (4-2*z)*(2*z-3)^2 * c₂ + (2*z-3)^3 * c₃

set_option maxHeartbeats 1000000 in
theorem exterior (h : Valid a b c) (g : 18/10 ≤ d)
    (l : 0 ≤ t) (u : t ≤ 2) (e : 0 ≤ q) :
    309/200*t - 43/400*t^2 + 49/200*q ≤ far d a b c t q := by
  have r := mul_le_mul_of_nonneg_right h.a_min e
  have s := mul_le_mul_of_nonneg_right h.b_max e
  have w := mul_le_mul_of_nonneg_right h.b_min (sq_nonneg q)
  have j := mul_le_mul_of_nonneg_right h.c_max e
  have k := mul_le_mul_of_nonneg_right h.c_min (sq_nonneg q)
  have n := mul_le_mul_of_nonneg_right h.c_max (sq_nonneg q)
  have m := mul_le_mul_of_nonneg_right h.c_min (pow_nonneg e 3)
  have a₀ : 0 ≤ 4*a+4*b*q-10*b+32*c*q^2-52*c*q+16*c-49/200 := by
    linarith only [h.a_min,h.b_max,h.c_min,mul_le_mul_of_nonneg_right h.b_min e,
      j,k,sq_nonneg (q-2/3),e,sq_nonneg q]
  have a₁ : 0 ≤ 2*(8*a*q+4*a+8*b*q^2-12*b*q-11*b+64*c*q^3-8*c*q^2-72*c*q+
      16*c+d)-309/100-49/50*q := by
    linarith only [g,h.a_min,h.b_max,h.c_min,r,s,w,j,n,m,e,sq_nonneg q,
      pow_nonneg e 3,sq_nonneg (q-10/9)]
  have a₂ : 0 ≤ 2*(12*a*q+8*a+12*b*q^2-14*b*q-9*b+96*c*q^3+100*c*q^2-72*c*q-
      32*c+3*d)-221/25-147/100*q := by
    linarith only [g,h.a_min,h.b_max,h.c_max,r,s,w,j,k,m,e,sq_nonneg q,pow_nonneg e 3,sq_nonneg (q-1/10)]
  have a₃ : 0 ≤ 2*(8*a*q+4*a+8*b*q^2-12*b*q-b+64*c*q^3+120*c*q^2-24*c*q+
      16*c+3*d)-841/100-49/50*q := by
    linarith only [g,h.a_min,h.b_max,h.c_min,r,s,w,j,k,m,e,sq_nonneg q,pow_nonneg e 3]
  have a₄ : 0 ≤ 2*(2*a*q+2*b*q^2-5*b*q-3*b+16*c*q^3+38*c*q^2-32*c*q+d)-
      133/50-49/200*q := by
    linarith only [g,h.b_max,r,s,w,j,k,m,e,sq_nonneg q,pow_nonneg e 3,sq_nonneg (q-1/3)]
  have v : 0 ≤ 1-t/2 := by linarith
  unfold far
  linear_combination q*(1-t/2)^4 * a₀ + t/2*(1-t/2)^3 * a₁ +
    (t/2)^2*(1-t/2)^2 * a₂ + (t/2)^3*(1-t/2) * a₃ + (t/2)^4 * a₄

end Dipolar.SecondBorder
