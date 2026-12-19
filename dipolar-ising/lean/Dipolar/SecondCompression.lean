module

public import Dipolar.SecondLevels

/-!
# Preservation of all five-row windows under compression
-/

@[expose] public section
noncomputable section
open Real Dipolar.SecondPolynomial Dipolar.SecondData
open Finset Dipolar.PlaneKernel
open Dipolar.StripeStrip (Mask row)
open Dipolar.SecondBudget (cheap)
open scoped Classical
open Dipolar.SecondLevels
namespace Dipolar.SecondCompression

def reduce (n : Span) : Span := ⟨min n.a 4,min n.b 4,min n.c 4⟩

def offset (j k : ℤ) (u : ℕ) : ℤ := if j < k then 0 else (u:ℤ) - min (u:ℤ) 4

def embed (n : Span) (j : ℤ) :=
  j + offset j 0 n.a + offset j (reduce n).a n.b +
    offset j ((↑(reduce n).a:ℤ)+(reduce n).b) n.c

theorem shrink (n : Span) (p : positive n) : positive (reduce n) ∧ short (reduce n) := by
  simp only [positive,short,reduce] at p ⊢
  omega

theorem mono {i j : ℤ} (p : i ≤ j) (k : ℤ) (u : ℕ) : offset i k u ≤ offset j k u := by
  unfold offset;split_ifs <;> omega

theorem order (n : Span) : StrictMono (embed n) := by
  intro i j h
  exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le
    (add_lt_add_of_lt_of_le h (mono h.le _ _)) (mono h.le _ _)) (mono h.le _ _)

theorem window (n : Span) (j : ℤ) {s : ℤ} (a : 0 ≤ s) (b : s ≤ 4) (z : ℕ) :
    flag n (embed n j+s) z = flag (reduce n) (j+s) z := by
  simp only [flag,embed,reduce,offset,Nat.cast_min,Nat.cast_ofNat]
  split_ifs <;> first | rfl | omega

theorem transport {n : Span} {f : ℤ → ℕ} {l : ℤ} {A : Finset Site}
    (v : encodes n l f A) (i j : ℤ) {s : ℤ} (a : 0 ≤ s) (b : s ≤ 4) :
    (i,l+embed n j+s) ∈ A ↔ flag (reduce n) (j+s) (f i) = true := by
  rw [add_assoc,v,window n j a b]

end Dipolar.SecondCompression
