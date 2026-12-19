module

public import Dipolar.StripBlocks

/-!
# Scanning a compressed change by columns

The bits of a letter are ordered from the first to the fourth
row. The two flags record whether each middle row represents a
single row or a longer run. Without flags we use the cheaper
of the two possibilities in each column separately.
-/

@[expose] public section
open Dipolar.StripeStencil
namespace Dipolar.StripWord

def bit (n j : ℕ) := ((n >>> j) &&& 1) == 1
def letter (a b c d : Bool) := a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat

def row (a b c i : ℕ) : Row := ⟨bit a i,bit b i,bit c i⟩

def edge (v : ℕ) (a b : Row) := score v blank blank a + score v blank a b
def middle (v : ℕ) (a b c : Row) (t : Bool) :=
  if t then centered v a b b + centered v b b c else centered v a b c

def cost (v a b c : ℕ) (p q : Bool) :=
  let A := row a b c 0
  let B := row a b c 1
  let C := row a b c 2
  let D := row a b c 3
  edge v A B + middle v A B C p + seam v B C + (edge v D C + middle v D C B q)

def least (v a b c : ℕ) :=
  let A := row a b c 0
  let B := row a b c 1
  let C := row a b c 2
  let D := row a b c 3
  edge v A B + min (middle v A B C false) (middle v A B C true) + seam v B C +
    (edge v D C + min (middle v D C B false) (middle v D C B true))

theorem cheaper (v a b c : ℕ) (p q : Bool) : least v a b c ≤ cost v a b c p q := by
  have h (a b c : Row) (p : Bool) :
      min (middle v a b c false) (middle v a b c true) ≤ middle v a b c p := by
    cases p
    · exact min_le_left _ _
    exact min_le_right _ _
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (h _ _ _ p)) le_rfl)
    (Nat.add_le_add le_rfl (h _ _ _ q))

def bill (p q : Bool) (v a b : ℕ) : List ℕ → ℕ
  | [] => cost v a b 0 p q + cost (StripeStencil.next v) b 0 0 p q
  | c :: t => cost v a b c p q + bill p q (StripeStencil.next v) b c t

def run (p q : Bool) (v : ℕ) (t : List ℕ) := bill p q v 0 0 t

def all16 (f : ℕ → Bool) :=
  ((f 0 && f 1 && f 2 && f 3) && (f 4 && f 5 && f 6 && f 7)) &&
  ((f 8 && f 9 && f 10 && f 11) && (f 12 && f 13 && f 14 && f 15))

theorem checked {f : ℕ → Bool} (h : all16 f = true) {c : ℕ} (v : c < 16) : f c = true := by
  simp only [all16,Bool.and_eq_true] at h
  interval_cases c <;> tauto

end Dipolar.StripWord
