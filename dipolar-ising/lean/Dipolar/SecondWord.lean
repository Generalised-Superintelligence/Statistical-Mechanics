module

public import Dipolar.SecondCost
public import Dipolar.SecondExhaustion

/-!
# Completeness for finite changes of arbitrary horizontal extent
-/

@[expose] public section
open Dipolar.SecondLevels (Span flag height bit)
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary
open Dipolar.OrdinaryTie (phase)
open Dipolar.PatternTable (run)
open Dipolar.RectangleFlip (reversal)
open Dipolar.SecondScan Dipolar.SecondCounting
open Dipolar.SecondCompression (reduce embed)
open scoped Classical
open Dipolar.SecondReading Dipolar.SecondStencils
open Dipolar.SecondOrientation (price)
open Dipolar.SecondBudget (cheap)
open Dipolar.SecondLevels (encodes bounded positive)
namespace Dipolar.SecondWord

def word (f : ℤ → ℕ) (x : ℤ) : ℕ → List ℕ
  | 0 => []
  | r+1 => f x :: word f (x+1) r

variable {n : Span} {w : ℕ} {l x : ℤ} {f : ℤ → ℕ} {A : Finset Site}

theorem total (p : w = 2 ∨ w = 3) (m : Span) (f : ℤ → ℕ) (x : ℤ) (r : ℕ) :
    cost m w (hist w f x) (word f x r) =
      ∑ i ∈ range r, charge m w (hist w f (x+i)) (f (x+i)) := by
  induction r generalizing x with
  | zero => simp [word,cost]
  | succ r ih =>
    rw [word,cost,SecondReading.next p,ih,sum_range_succ']
    simp only [Nat.cast_zero,add_zero,Nat.cast_add,Nat.cast_one,← add_assoc,
      add_right_comm x (1:ℤ)]
    exact Nat.add_comm ..

theorem append (f : ℤ → ℕ) (x : ℤ) (r t : ℕ) :
    word f x (r+t) = word f x r ++ word f (x+r) t := by
  induction r generalizing x with
  | zero => simp [word]
  | succ r ih =>
    rw [Nat.succ_add,word,word,ih]
    simp only [List.cons_append,Nat.cast_add,Nat.cast_one]
    rw [show x+1+r = x+((r:ℤ)+1) by omega]

theorem ends (b : bounded f) (r : ℕ) (g : f (x+r) ≠ 0) (d : ℕ) :
    SecondSearch.ends d (word f x (r+1)) := by
  induction r generalizing x d with
  | zero =>
    rw [word,word,SecondSearch.ends,SecondSearch.ends]
    exact ⟨b _,by simpa using g⟩
  | succ r ih =>
    rw [word,SecondSearch.ends]
    refine ⟨b _,ih ?_ _⟩
    rwa [show x+1+r = x+((r+1:ℕ):ℤ) by omega]

theorem initial (w : ℕ) (h : ∀ i < x, f i = 0) : start (residue w x) = hist w f x := by
  simp only [hist,start,h _ (show x-1 < x by omega),h _ (show x-2 < x by omega),
    h _ (show x-3 < x by omega),h _ (show x-4 < x by omega)]

theorem final (r : ℕ) (h : ∀ i > x+r, f i = 0) :
    word f x (r+1) ++ [0,0,0,0] = word f x (r+1+4) := by
  rw [append f x (r+1) 4]
  congr 1
  simp only [word]
  exact congrArg₂ List.cons (h _ (by omega)).symm (congrArg₂ List.cons (h _ (by omega)).symm
    (congrArg₂ List.cons (h _ (by omega)).symm (congrArg₂ List.cons (h _ (by omega)).symm rfl)))

theorem shape (p : w = 2 ∨ w = 3) (c : cheap w A)
    (u : positive n) (b : bounded f) (a : encodes n l f A) (r : ℕ)
    (hx : f x ≠ 0) (hy : f (x+r) ≠ 0) (L : ∀ i < x, f i = 0)
    (R : ∀ i > x+r, f i = 0) :
    allowed (reduce n) w (residue w x) (word f x (r+1)) = true := by
  obtain ⟨m,q⟩ := SecondCompression.shrink _ u
  have t : bill (reduce n) w (start (residue w x)) (word f x (r+1)) ≤ limit w := by
    rw [bill,initial w L,final r R,total p]
    exact SecondCost.charge_bound p c u a x _
  exact SecondExhaustion.classify p m q (residue_lt (by omega) x) hx (ends b r hy 0) t

theorem extent (d : A.Nonempty) (u : positive n) (b : bounded f) (a : encodes n l f A) :
    ∃ (x : ℤ) (r : ℕ), f x ≠ 0 ∧ f (x+r) ≠ 0 ∧ (∀ i < x, f i = 0) ∧
      ∀ i > x+r, f i = 0 := by
  obtain ⟨⟨x,i⟩,k,h⟩ := exists_min_image A Prod.fst d
  obtain ⟨⟨y,j⟩,e,g⟩ := exists_max_image A Prod.fst d
  have z : x ≤ y := h _ e
  have t : x+(↑(y-x).toNat:ℤ) = y := by omega
  refine ⟨x,(y-x).toNat,(SecondLevels.support u b a x).mpr ⟨i,k⟩,?_,?_,?_⟩
  · rw [t]
    exact (SecondLevels.support u b a y).mpr ⟨j,e⟩
  · intro m l
    by_contra v
    obtain ⟨j,r⟩ := (SecondLevels.support u b a m).mp v
    exact not_le.mpr l (h _ r)
  · rw [t]
    intro m l
    by_contra v
    obtain ⟨j,r⟩ := (SecondLevels.support u b a m).mp v
    exact not_le.mpr l (g _ r)

end Dipolar.SecondWord
