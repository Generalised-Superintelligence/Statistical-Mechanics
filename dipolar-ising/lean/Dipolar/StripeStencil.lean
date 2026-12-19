module

public import Dipolar.AxialRight

/-!
# A nonnegative integer score on three consecutive rows

Each row shows three neighboring spins. A column of the
background is constant. The phase index records whether
its left or right neighbor has the same sign. Index zero
is used for the alternating stripe and has neither match.
-/

@[expose] public section
namespace Dipolar.StripeStencil

structure Row where
  left : Bool
  mid : Bool
  right : Bool
  deriving DecidableEq, Repr

def blank : Row := ⟨false,false,false⟩

def next (v : ℕ) := if v == 0 then 0 else 3-v

def read (v : ℕ) (a : Row) : Row :=
  ⟨(v == 2) ^^ a.left, !a.mid, (v == 1) ^^ a.right⟩

def same (a b c : Bool) := (a == b && b == c).toNat

def lost (a b c d e : Bool) :=
  let n := (a == b).toNat + (a == c).toNat + (a == d).toNat + (a == e).toNat
  if n == 0 then 3 else if n == 1 || n == 4 then 1 else 0

def bend (a b c d : Bool) :=
  if a == b then (c != d).toNat
  else if c == d then 1 else if a == c then 0 else 4

def near (a b c : Row) :=
  276 * lost b.mid b.left b.right a.mid c.mid +
  65 * (same a.left c.mid b.right + same a.right c.mid b.left +
    same c.left a.mid b.right + same c.right a.mid b.left)

def side (b c : Row) :=
  60 * (bend b.left b.mid c.left c.mid + bend b.mid b.right c.mid c.right)

def centered (v : ℕ) (a b c : Row) := near (read v a) (read v b) (read v c)
def seam (v : ℕ) (b c : Row) := side (read v b) (read v c)
def score (v : ℕ) (a b c : Row) := centered v a b c + seam v b c

theorem next_bound {v : ℕ} (p : v < 3) : next v < 3 := by
  interval_cases v <;> decide

theorem lost_rev (a b c d e : Bool) : lost a b c d e = lost a b c e d := by
  unfold lost
  rw [add_right_comm]

theorem bend_rev (a b c d : Bool) : bend a b c d = bend c d a b := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem symmetric (v : ℕ) (a b c : Row) : centered v a b c = centered v c b a := by
  unfold centered near
  rw [lost_rev]
  omega

theorem seam_rev (v : ℕ) (a b : Row) : seam v a b = seam v b a := by
  unfold seam side
  rw [bend_rev,bend_rev (read v a).mid]

theorem unchanged (v : ℕ) (a : Row) : seam v a a = 0 := by
  have h (i j : Bool) : bend i j i j = 0 := by cases i <;> cases j <;> rfl
  simp [seam,side,h]

theorem empty (v : ℕ) : score v blank blank blank = 0 := by
  by_cases h : v = 2
  · subst v; rfl
  by_cases e : v = 1
  · subst v; rfl
  simp [score,unchanged,centered,read,beq_eq_false_iff_ne.mpr h,beq_eq_false_iff_ne.mpr e]
  rfl

end Dipolar.StripeStencil
