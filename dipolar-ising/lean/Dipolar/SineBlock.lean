module

public import Dipolar.EdgeSeries

/-!
# A finite Green identity for the interpolation coefficients

The block vanishes at the right endpoint. Its second difference
satisfies a constant-coefficient recurrence. Pairing with another
solution reduces three moments to two boundary terms. The same
identity treats cosine modes, total mass and the first moment.
-/

@[expose] public section
noncomputable section
open Finset Real
open Dipolar.EdgeSeries

namespace Dipolar.SineBlock

def coeff (r : ℝ) (j n : ℕ) := r^n - r^(2*j-n)
def test (r : ℝ) (j : ℕ) (v : ℕ → ℝ) :=
  ∑ n ∈ Ico 1 j, coeff r j n * v n

def solves (z : ℝ) (v : ℕ → ℝ) : Prop :=
  ∀ n, v (n+2) = 2*z*v (n+1) - v n

variable {r z : ℝ} {j n : ℕ} {v : ℕ → ℝ}

theorem nonnegative (p : 0 ≤ r) (q : r ≤ 1) (a : n ≤ j) : 0 ≤ coeff r j n :=
  sub_nonneg.mpr (pow_le_pow_of_le_one p q (by omega))

theorem recurrence (r : ℝ) (b : 1 ≤ n) (a : n < j) :
    r * (coeff r j (n-1) + coeff r j (n+1)) =
      (1+r^2) * coeff r j n := by
  simp only [coeff,mul_add,mul_sub,← pow_succ' r,
    show n-1+1 = n by omega,show 2*j-(n-1)+1 = 2*j-n+2 by omega,
    show 2*j-(n+1)+1 = 2*j-n by omega]
  rw [pow_add r (2*j-n),pow_succ r (n+1),pow_succ r n]
  ring

def flux (r : ℝ) (j : ℕ) (v : ℕ → ℝ) (n : ℕ) :=
  r * (coeff r j (n-1) * v n - coeff r j n * v (n-1))

theorem step (r : ℝ) (a : 1 ≤ n) (b : n < j) (e : solves z v) :
    (1-2*r*z+r^2) * (coeff r j n * v n) =
      flux r j v n - flux r j v (n+1) := by
  have t := e (n-1)
  rw [show n-1+2 = n+1 by omega,show n-1+1 = n by omega] at t
  simp only [flux,Nat.add_sub_cancel,t]
  linear_combination -v n * recurrence r a b

theorem green (r : ℝ) (a : 1 ≤ j) (e : solves z v) :
    (1-2*r*z+r^2) * test r j v =
      r * (1-(r^j)^2) * v 1 + ((r^j)^2-r^2) * v 0 -
        r^j * (1-r^2) * v j := by
  have h : (1-2*r*z+r^2) * test r j v = flux r j v 1 - flux r j v j := by
    rw [test,mul_sum,← neg_sub (flux r j v j),← sum_Ico_sub (flux r j v) a,← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    rw [neg_sub]
    exact step r (mem_Ico.mp hi).1 (mem_Ico.mp hi).2 e
  rw [h,flux,flux]
  simp only [coeff,Nat.sub_zero,Nat.sub_self,pow_zero,show 2*j-j = j by omega,
    sub_self,zero_mul,show 2*j-(j-1) = j+1 by omega]
  have u : r * r^(2*j-1) = (r^j)^2 := by
    rw [← pow_succ',show 2*j-1+1 = 2*j by omega,mul_comm 2 j,pow_mul]
  have k : r * r^(j-1) = r^j := by rw [← pow_succ',show j-1+1 = j by omega]
  rw [mul_comm 2 j,pow_mul r j 2,pow_succ r j]
  rw [mul_comm 2 j] at u
  linear_combination v 0 * u - v j * k

theorem symbol (r x : ℝ) (a : 1 ≤ j) :
    (1-2*r*cos x+r^2) * test r j (cosine x) =
      r * (1-(r^j)^2) * cos x + ((r^j)^2-r^2) -
        r^j * (1-r^2) * cosine x j := by
  simpa only [show cosine x 1 = cos x by simp [cosine],
    show cosine x 0 = 1 by simp [cosine],mul_one] using
    green r a (show solves (cos x) (cosine x) from EdgeSeries.recurrence x)

theorem mass (r : ℝ) (a : 1 ≤ j) :
    (1-r)^2 * test r j (fun _ => 1) =
      r * (1-(r^j)^2) + ((r^j)^2-r^2) - r^j * (1-r^2) := by
  rw [show (1-r)^2 = 1-2*r*1+r^2 by ring]
  simpa only [mul_one] using green r a (show solves 1 (fun _ => 1) by intro n; norm_num)

theorem moment (r : ℝ) (a : 1 ≤ j) :
    (1-r)^2 * test r j Nat.cast = r * (1-(r^j)^2) - r^j * (1-r^2) * j := by
  rw [show (1-r)^2 = 1-2*r*1+r^2 by ring]
  simpa only [Nat.cast_one,Nat.cast_zero,mul_one,mul_zero,add_zero] using green r a
    (show solves 1 Nat.cast by intro n; push_cast; ring)

end Dipolar.SineBlock
