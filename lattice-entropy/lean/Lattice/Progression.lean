module

public import Lattice.FourPoint

/-!
# The addition law on an arithmetic progression

A repeated gap gives the second-order recurrence. The ratio in that
recurrence cannot be elliptic. A positive deficit from one would at
least double at every doubling of the gap, contrary to positivity.
-/

@[expose] public section
noncomputable section
open Real Filter Set Topology
open Lattice.FourPoint
namespace Lattice.Progression

structure Solution (s : ℝ → ℝ) : Prop where
  zero : s 0 = 0
  pos : ∀ x, 0 < x → 0 < s x
  add : Addition s

def ratio (s : ℝ → ℝ) (x : ℝ) := s (2*x)/(2*s x)

variable {s : ℝ → ℝ} (u : Solution s) {x y : ℝ}
include u

theorem positive (p : 0 < x) : 0 < ratio s x :=
  div_pos (u.pos _ (by positivity)) (mul_pos zero_lt_two (u.pos x p))

theorem twice (p : 0 < x) : s (2*x) = 2 * ratio s x * s x := by
  have e := u.pos _ p
  unfold ratio
  field_simp

theorem recurrence (p : 0 < x) (q : 0 < y) :
    s (y+x+x) = 2 * ratio s x * s (y+x) - s y := by
  have e := u.add y x x q p p
  rw [← two_mul x,twice u p] at e
  apply mul_right_cancel₀ (u.pos x p).ne'
  linarith only [e]

theorem doubling (p : 0 < x) : ratio s (2*x) = 2*(ratio s x)^2-1 := by
  have e := recurrence u p p
  have f := recurrence u p (show 0 < 2*x by positivity)
  rw [← two_mul x] at e
  rw [show 2*x+x+x = 2*(2*x) by ring,e,twice u (by positivity : 0 < 2*x)] at f
  have v := twice u p
  apply mul_right_cancel₀ (u.pos _ (show 0 < 2*x by positivity)).ne'
  linarith only [f,v]

theorem lower (p : 0 < x) : 1 ≤ ratio s x := by
  by_contra! h
  have e (n : ℕ) : 2^n*(1-ratio s x) ≤ 1-ratio s (2^n*x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have l : 0 < 2^n*x := by positivity
      have g := mul_nonneg (positive u l).le (le_trans (show 0 ≤ 2^n*(1-ratio s x)
        from by have := sub_pos.mpr h; positivity) ih)
      rw [pow_succ',mul_assoc _ _ x,doubling u l]
      nlinarith only [g,ih]
  obtain ⟨n,r⟩ := pow_unbounded_of_one_lt (1/(1-ratio s x)) (by norm_num : (1:ℝ)<2)
  have l := (div_lt_iff₀ (sub_pos.mpr h)).mp r
  linarith only [l,e n,positive u (show 0 < 2^n*x by positivity)]

theorem same {t : ℝ → ℝ} (v : Solution t) (p : 0 < x) (h : ratio s x = ratio t x) (n : ℕ) :
    s (n*x) * t x = t (n*x) * s x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [u.zero,v.zero]
  | one => simp [mul_comm]
  | more n a b =>
    rcases eq_or_ne n 0 with z|z
    · subst n
      norm_num
      rw [twice u p,twice v p,h]
      ring
    have q : 0 < (n:ℝ)*x := by positivity
    rw [show (↑(n+2):ℝ)*x = n*x+x+x by push_cast; ring,recurrence u p q,recurrence v p q,h]
    rw [show (↑(n+1):ℝ)*x = n*x+x by push_cast; ring] at b
    linear_combination (2 * ratio t x)*b - a

theorem multiples {t : ℝ → ℝ} (v : Solution t) (p : 0 < x)
    (h : ratio s x = ratio t x) (n : ℕ) (g : 0 < n) :
    ratio s (n*x) = ratio t (n*x) := by
  have l : 0 < (n:ℝ)*x := by positivity
  have e := same u v p h (2*n)
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc] at e
  rw [twice u l,twice v l,show ∀ a b c : ℝ, a*b*c = a*(b*c) by intros; ring,
      show 2 * ratio t (↑n*x) * t (↑n*x) * s x =
        2 * ratio t (↑n*x) * (t (↑n*x)*s x) by ring,← same u v p h n] at e
  exact mul_left_cancel₀ two_ne_zero
    (mul_right_cancel₀ (mul_pos (u.pos _ l) (v.pos _ p)).ne' e)

end Lattice.Progression
