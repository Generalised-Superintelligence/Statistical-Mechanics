module

public import Dipolar.SecondPolynomial

/-!
# Positivity on the central part of the Fourier square

The mixed correction can be negative near the origin. Keeping the
positive quadratic term in p allows completion of a square against
the axial remainder. The two univariate inequalities below are exact
polynomial identities.
-/

@[expose] public section
noncomputable section
open Dipolar.SecondPolynomial Dipolar.SecondData

namespace Dipolar.SecondCentral

def A (z : ℝ) := 4*(348/1000) + 91/1000*(-10+8*z-4*z^2) +
  306/10000*(-64+104*z-96*z^2+32*z^3) + 288/1000
def B (z : ℝ) := 4*(88/1000) + 3/100*(76-32*z-16*z^2) - 14/100
def C (z : ℝ) := 33/1000 + 3/100*(1/2-z)
def D (z : ℝ) := 275/100-205/100*z
def V (z : ℝ) := (1-z)*(1/2-z)

variable {z p a b c : ℝ}

theorem leading (l : 0 ≤ z) (u : z ≤ 1) :
    0 ≤ 76-32*z-16*z^2 ∧ 0 < B z := by
  have e : 0 ≤ 76-32*z-16*z^2 := by nlinarith
  exact ⟨e,by unfold B;linarith only [e]⟩

theorem bound (h : Valid a b c) (l : 0 ≤ z) (u : z ≤ 1) (e : 0 ≤ p) :
    A z + B z * p ≤ G a b c z p + 288/1000 - 14/100*p := by
  have g : -10+8*z-4*z^2 ≤ 0 := by nlinarith [sq_nonneg (z-1)]
  have k : -64+104*z-96*z^2+32*z^3 ≤ 0 := by
    linarith only [u,show 0 ≤ (1-z)^3 from pow_nonneg (sub_nonneg.mpr u) _]
  have t : 0 ≤ c := by linarith only [h.c_min]
  unfold A B G
  linarith only [h.a_min,mul_le_mul_of_nonpos_right h.b_max g,
    mul_le_mul_of_nonpos_right h.c_max k,mul_le_mul_of_nonneg_right h.b_min e,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.c_min (leading l u).1) e,
    mul_nonneg t (sq_nonneg p)]

theorem discriminant (l : 0 ≤ z) (u : z ≤ 1/2) :
    D z ^ 2 ≤ 32 * B z * C z * (2-z) := by
  have e : 32*B z*C z*(2-z) - D z^2 =
      (92924*(1-2*z)^4 + 228460*(2*z)*(1-2*z)^3 + 136091*(2*z)^2*(1-2*z)^2 +
        50658*(2*z)^3*(1-2*z) + 21303*(2*z)^4)/1000000 := by
    unfold B C D;ring
  have t : 0 ≤ 1-2*z := by linarith
  rw [← sub_nonneg,e]
  positivity

theorem linear (u : z ≤ 1/2) : 0 ≤ A z + D z * V z := by
  have h : 0 ≤ 47023-26770*z := by linarith
  have e : A z + D z * V z =
      (47023-26770*z)/25000*(z-3/10)^2 + (43293-36690*z)/2500000 := by
    unfold A D V; ring
  rw [e]
  exact add_nonneg (by positivity) (by linarith)

theorem completion (l : 0 ≤ z) (u : z ≤ 1/2) (e : 0 ≤ p) :
    0 ≤ C z * N z + (A z + B z * p)*p := by
  have t := (leading l (by linarith : z ≤ 1)).2
  have r : N z = 8*(2-z)*V z ^ 2 := by unfold N F V;ring
  have q : D z * V z * p ≤ C z * N z + B z*p^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*B z by positivity)
    rw [r]
    linarith only [sq_nonneg (2*B z*p-D z*V z),
      mul_le_mul_of_nonneg_right (discriminant l u) (sq_nonneg (V z))]
  linarith only [q,mul_nonneg (linear u) e]

theorem outer (l : 1/2 ≤ z) (u : z ≤ 1) (e : 0 ≤ p) :
    0 ≤ A z + B z * p := by
  have h : 0 ≤ 2*z-1 := by linarith
  have k : 0 ≤ 2-2*z := by linarith
  have t := (leading (by linarith : 0 ≤ z) u).2
  have a : A z = (319*(2-2*z)^3 + 4315*(2-2*z)^2*(2*z-1) +
      5382*(2-2*z)*(2*z-1)^2 + 1998*(2*z-1)^3)/5000 := by unfold A;ring
  rw [a]
  positivity

theorem small (h : Valid a b c) (l : 0 ≤ z) (u : z ≤ 1/2) (e : 0 ≤ p) :
    2/1000*p + 2/1000*N z + 14/100*p^2 ≤
      (35/1000 + 3/100*(1/2-z))*N z + (G a b c z p + 29/100)*p := by
  have t := completion l u e
  unfold C at t
  linarith only [t,mul_le_mul_of_nonneg_right (bound h l (by linarith) e) e]

theorem middle (h : Valid a b c) (l : 1/2 ≤ z) (u : z ≤ 1) (e : 0 ≤ p) :
    2/1000*p + 14/100*p^2 ≤ (G a b c z p + 29/100)*p := by
  linarith only [mul_le_mul_of_nonneg_right
    ((outer l u e).trans (bound h (by linarith) u e)) e]

end Dipolar.SecondCentral
