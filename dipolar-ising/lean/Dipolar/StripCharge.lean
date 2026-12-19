module

public import Dipolar.StripScan

/-!
# The four-bit encoding preserves the compressed score
-/

@[expose] public section
noncomputable section
open Finset Dipolar.StripeStrip Dipolar.StripMargins Dipolar.StripBlocks
open Dipolar.StripWord Dipolar.StripSound
open scoped Classical
open Dipolar.StripScan
namespace Dipolar.StripCharge

def pack (a b c d : Mask) (i : ℤ) := letter (a i) (b i) (c i) (d i)

theorem bits (a b c d : Bool) :
    bit (letter a b c d) 0 = a ∧ bit (letter a b c d) 1 = b ∧
    bit (letter a b c d) 2 = c ∧ bit (letter a b c d) 3 = d ∧
    letter a b c d < 16 ∧ (letter a b c d = 0 ↔ a = false ∧ b = false ∧ c = false ∧ d = false) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem rows (a b c d : Mask) (i : ℤ) :
    (let y := pack a b c d
     StripWord.row (y (i-1)) (y i) (y (i+1)) 0 = cells a i ∧
     StripWord.row (y (i-1)) (y i) (y (i+1)) 1 = cells b i ∧
     StripWord.row (y (i-1)) (y i) (y (i+1)) 2 = cells c i ∧
     StripWord.row (y (i-1)) (y i) (y (i+1)) 3 = cells d i) := by
  have h (j : ℤ) := bits (a j) (b j) (c j) (d j)
  simp only [StripWord.row,pack,cells,(h _).1,(h _).2.1,(h _).2.2.1,(h _).2.2.2.1,
    and_self]

theorem flank_sum (W : Window) (a b c : Mask) (p : Bool) :
    flank W a b c p = ∑ i ∈ Icc W.lo W.hi,
      (edge (W.phase i) (cells a i) (cells b i) +
        middle (W.phase i) (cells a i) (cells b i) (cells c i) p) := by
  have e (i : ℤ) : cells empty i = StripeStencil.blank := rfl
  cases p <;> simp [flank,outer,step_sum,inside,e,edge,middle,sum_add_distrib]

theorem assemble (W : Window) (a b c d : Mask) (p q : Bool) :
    ∑ i ∈ Icc W.lo W.hi, charge W (pack a b c d) p q i = total W a b c d p q := by
  rw [total,flank_sum,flank_sum,joint,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  obtain ⟨e,f,g,h⟩ := rows a b c d i
  simp only [charge,cost,e,f,g,h]

variable {W : Window} {a b c d : Mask}

theorem out (ta : fits W a) (tb : fits W b) (tc : fits W c) (td : fits W d)
    {i : ℤ} (h : i ≤ W.lo ∨ W.hi ≤ i) : pack a b c d i = 0 :=
  (bits ..).2.2.2.2.2.mpr ⟨outside ta _ h,outside tb _ h,outside tc _ h,outside td _ h⟩

def size (W : Window) := (W.hi-W.lo-1).toNat
def text (W : Window) (a b c d : Mask) := word (pack a b c d) W.lo (size W)

theorem equality (ta : fits W a) (tb : fits W b) (tc : fits W c) (td : fits W d)
    (v : W.lo < W.hi) (p q : Bool) :
    run p q (W.phase W.lo) (text W a b c d) = total W a b c d p q := by
  have h : W.lo + ↑(size W) + 1 = W.hi := by unfold size; omega
  have o := @out W a b c d ta tb tc td
  have t : pad (pack a b c d) W.lo (size W) := ⟨o (by omega),o (by omega)⟩
  have e := scan W p q t
  rw [h,assemble,out ta tb tc td (show W.lo - 1 ≤ W.lo ∨ W.hi ≤ W.lo-1 by omega),
    out ta tb tc td (.inl le_rfl)] at e
  exact e

end Dipolar.StripCharge
