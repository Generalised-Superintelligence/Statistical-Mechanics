module

public import Dipolar.StripSound

/-!
# Words with empty exterior columns

The scan starts at the left exterior column. It reads the first
occupied column as lookahead and ends by reading two zeros.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.StripeStrip Dipolar.StripMargins Dipolar.StripBlocks
open Dipolar.StripWord Dipolar.StripSound
open scoped Classical
namespace Dipolar.StripScan

def word (f : ℤ → ℕ) (i : ℤ) : ℕ → List ℕ
  | 0 => []
  | n+1 => f (i+1) :: word f (i+1) n

def pad (f : ℤ → ℕ) (i : ℤ) (n : ℕ) :=
  f (i+n+1) = 0 ∧ f (i+n+2) = 0

def charge (W : Window) (f : ℤ → ℕ) (p q : Bool) (j : ℤ) :=
  cost (W.phase j) (f (j-1)) (f j) (f (j+1)) p q

variable {f : ℤ → ℕ} {i : ℤ} {n : ℕ}

theorem tail (e : pad f i (n+1)) : pad f (i+1) n := by
  simp only [pad,Nat.cast_succ] at e ⊢
  rwa [show i+1+n = i+((n:ℤ)+1) by omega]

theorem scan (W : Window) (p q : Bool) (e : pad f i n) :
    bill p q (W.phase i) (f (i-1)) (f i) (word f i n) =
      ∑ j ∈ Icc i (i+n+1), charge W f p q j := by
  induction n generalizing i with
  | zero =>
    have g : Icc i (i+(↑(0:ℕ):ℤ)+1) = {i,i+1} := by
      ext j
      simp only [mem_Icc,mem_insert,mem_singleton]
      omega
    simp only [pad,Nat.cast_zero,add_zero] at e
    rw [g,sum_insert (by simp),sum_singleton,word,bill,charge,charge,W.step,
      add_sub_cancel_right,show i+1+1 = i+2 by omega,e.1,e.2]
  | succ n ih =>
    have g : Icc i (i+↑(n+1:ℕ)+1) = insert i (Icc (i+1) (i+1+n+1)) := by
      ext j
      simp only [mem_Icc,mem_insert]
      omega
    rw [g,sum_insert (by simp),word,bill,← ih (tail e),W.step,add_sub_cancel_right,charge]

theorem bound (a : ∀ i, f i < 16) (i : ℤ) (n : ℕ) : bounded (word f i n) := by
  induction n generalizing i with
  | zero => simp [word,bounded]
  | succ n h =>
    intro c hc
    rw [word,List.mem_cons] at hc
    rcases hc with rfl|hc
    · exact a _
    exact h _ _ hc

theorem final (a : f (i+n) ≠ 0) : ends (f i) (word f i n) := by
  induction n generalizing i with
  | zero => simpa [word,StripSound.ends] using a
  | succ n ih =>
    rw [word,StripSound.ends]
    apply ih
    rwa [show i+1+n = i+↑(n+1:ℕ) by omega]

theorem length (f : ℤ → ℕ) (i : ℤ) (n : ℕ) : (word f i n).length = n := by
  induction n generalizing i <;> simp_all [word]

theorem cell (f : ℤ → ℕ) (i : ℤ) (n r : ℕ) (t : r < n) :
    (word f i n)[r]? = some (f (i+1+r)) := by
  induction n generalizing i r with
  | zero => omega
  | succ n ih =>
    cases r with
    | zero => simp [word]
    | succ r =>
      rw [word,List.getElem?_cons_succ,ih _ r (by omega)]
      congr 2
      omega

theorem seen {k : ℤ} (s : i < k) (t : k ≤ i+n) {j : ℕ} (e : bit (f k) j = true) :
    (word f i n).any (fun c => bit c j) = true := by
  have h := cell f i n (k-i-1).toNat (by omega)
  rw [show i+1+↑(k-i-1).toNat = k by omega] at h
  exact List.any_eq_true.mpr ⟨_,List.mem_of_getElem? h,e⟩

end Dipolar.StripScan
