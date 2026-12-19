module

public import Dipolar.WideEnclosure

/-!
# Physical weights after removal of two harmless modes

The nearest-neighbour contribution cancels identically. The next
one is nonnegative. The discarded weights in these two modes therefore
give a lower bound for the corner test. In every other short mode the
natural error is measured after multiplication by s².
-/

@[expose] public section
noncomputable section
open Dipolar.HermiteWeights Dipolar.WideProfile Dipolar.WideEnclosure
open Dipolar.TailMoments (width)
open Dipolar.WidePowers (dim)

namespace Dipolar.WideControl

def saved (h n : ℕ) := if n ≤ 2 then C h n else H h n

variable {h n : ℕ}

theorem cubic (p : 4 ≤ n) :
    (n:ℝ)^3 * (5 / (400:ℝ)^(n-1)) ≤ 1/200000 := by
  induction n,p using Nat.le_induction with
  | base => norm_num
  | @succ k p ih =>
    have l : (4:ℝ) ≤ k := by exact_mod_cast p
    have j : ((k+1:ℕ):ℝ)^3 ≤ (2*(k:ℝ))^3 := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      linarith
    rw [show k+1-1=k-1+1 by omega,pow_succ (400:ℝ)]
    apply le_trans (mul_le_mul_of_nonneg_right j (by positivity))
    rw [show (2*(k:ℝ))^3*(5/(400^(k-1)*400)) = (k:ℝ)^3*(5/400^(k-1))/50 by ring]
    linarith

theorem square (p : 3 ≤ n) :
    (n:ℝ)^2 * (5 / (400:ℝ)^(n-1)) ≤ 3/10000 := by
  rcases p.eq_or_lt with rfl|l
  · norm_num
  have e := cubic l
  have a : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have j : (n:ℝ)^2 ≤ (n:ℝ)^3 := pow_le_pow_right₀ a (by decide)
  exact (mul_le_mul_of_nonneg_right j (by positivity)).trans (by linarith only [e])

theorem corrected (p : 1 ≤ n) (h : ℕ) :
    0 ≤ saved h n - C h n ∧ (n:ℝ)^2 * (saved h n - C h n) ≤ 3/10000 := by
  unfold saved
  split
  · norm_num
  · obtain ⟨i,j⟩ := satellite h p
    exact ⟨i,(mul_le_mul_of_nonneg_left j (sq_nonneg _)).trans (square (by omega))⟩

theorem short_error (a : 20 ≤ h) (w : 1 ≤ n) (l : n ≤ h) :
    (loc h n)^2 * |width h ^ 2 * saved h n - A (loc h n)| ≤ 1/625 := by
  have p := dim h
  have i := grid w l
  have d : loc h n ^ 2 ≤ 1 := by nlinarith only [i.1,i.2]
  have u := short_estimate a w l
  obtain ⟨b,c⟩ := corrected w h
  have t := abs_add_le (width h ^ 2 * C h n - A (loc h n)) (width h^2*(saved h n - C h n))
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) b),show width h ^ 2 * C h n - A (loc h n) +
    width h^2*(saved h n - C h n) = width h^2*saved h n - A (loc h n) by ring] at t
  have j : loc h n ^ 2 * width h^2 = (n:ℝ)^2 := by unfold loc;field_simp
  apply le_trans (mul_le_mul_of_nonneg_left t (sq_nonneg _))
  rw [mul_add,← mul_assoc,j]
  linarith only [c,mul_le_mul d u (abs_nonneg _) one_pos.le]

theorem long_error (a : 20 ≤ h) (w : 1 ≤ n) (l : n ≤ h) :
    |width h ^ 2 * H h (2*h+1-n) - B (loc h n)| ≤ (41/100000)*loc h n := by
  let k := 2*h+1-n
  have z : h+1 ≤ k := by unfold k;omega
  have t := dim h
  have p : width h ≤ k := by
    unfold width
    have := Nat.cast_le (α:=ℝ) |>.mpr z
    push_cast at this
    linarith
  obtain ⟨e,d⟩ := satellite h (show 1 ≤ k by omega)
  have b := (mul_le_mul (pow_le_pow_left₀ t.le p 3) d e (by positivity)).trans
    (cubic (by omega))
  have i : 1/width h ≤ loc h n :=
    div_le_div_of_nonneg_right (by exact_mod_cast w) t.le
  have j : width h^2 * (H h k - C h k) ≤ 1/200000*(1/width h) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ t]
    linarith only [b]
  have g := abs_add_le (width h ^ 2 * C h k - B (loc h n)) (width h^2*(H h k - C h k))
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) e),show width h ^ 2 * C h k - B (loc h n) +
    width h^2*(H h k - C h k) = width h^2*H h k - B (loc h n) by ring] at g
  exact g.trans (by linarith only [j,i,(grid w l).1,long_estimate a w l])

end Dipolar.WideControl
