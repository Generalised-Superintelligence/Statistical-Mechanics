module

public import Dipolar.SmallLevels

/-!
# Injecting every compressed scoring window into the original spins
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel
open Dipolar.StripeStrip (row)
open Dipolar.SecondLevels
open Dipolar.SmallScan (cap fit)
open Dipolar.SmallMarks (Candidate)
open scoped Classical
namespace Dipolar.SmallCompression

variable (H : ℕ)

def reduce (n : Span) : Span := ⟨min n.a (cap H),min n.b (cap H),min n.c (cap H)⟩

def offset (j k : ℤ) (u : ℕ) : ℤ := if j < k then 0 else (u:ℤ) - min (u:ℤ) (cap H : ℤ)

def embed (n : Span) (j : ℤ) :=
  j + offset H j 0 n.a + offset H j (reduce H n).a n.b +
    offset H j ((↑(reduce H n).a:ℤ)+(reduce H n).b) n.c

theorem scale (H : ℕ) : 4 ≤ cap H ∧ cap H ≤ 5 := by
  unfold cap;split <;> decide

theorem shrink (n : Span) (p : positive n) (g : H = 5 → n.b = 1 ∧ n.c = 1) :
    positive (reduce H n) ∧ SmallBits.short (reduce H n) ∧ fit H (reduce H n) := by
  have t := scale H
  simp only [positive,SmallBits.short,fit,reduce] at p ⊢
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
  intro h
  have k := g h
  omega

theorem mono {i j : ℤ} (p : i ≤ j) (k : ℤ) (u : ℕ) : offset H i k u ≤ offset H j k u := by
  unfold offset;split_ifs <;> omega

theorem order (n : Span) : StrictMono (embed H n) := by
  intro i j h
  exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le
    (add_lt_add_of_lt_of_le h (mono H h.le _ _)) (mono H h.le _ _)) (mono H h.le _ _)

theorem window (n : Span) (j : ℤ) {s : ℤ} (a : 0 ≤ s) (b : s ≤ (cap H : ℤ)) (z : ℕ) :
    flag n (embed H n j+s) z = flag (reduce H n) (j+s) z := by
  simp only [flag,embed,reduce,offset,Nat.cast_min]
  split_ifs <;> first | rfl | omega

theorem transport {n : Span} {f : ℤ → ℕ} {l : ℤ} {A : Finset Site}
    (v : encodes n l f A) (i j : ℤ) {s : ℤ} (a : 0 ≤ s) (b : s ≤ (cap H : ℤ)) :
    (i,l+embed H n j+s) ∈ A ↔ flag (reduce H n) (j+s) (f i) = true := by
  rw [add_assoc,v,window H n j a b]

end Dipolar.SmallCompression
