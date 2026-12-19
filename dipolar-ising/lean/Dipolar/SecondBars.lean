module

public import Dipolar.SecondWord
public import Dipolar.ColumnCriterion

/-!
# Recovering the original endpoints from the compressed columns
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
open Dipolar.RectangleFlip (boxAt)
open Dipolar.SingleColumn (vertical)
namespace Dipolar.SecondBars

variable {n : Span} {w z v : ℕ} {l x : ℤ} {f : ℤ → ℕ} {A : Finset Site}

theorem interval (u : positive n) (b : z < 8) (g : bar z = true) (j : ℤ) :
    lo n z < hi n z ∧ (flag n j z = true ↔ lo n z ≤ j ∧ j < (hi n z : ℤ)) := by
  unfold SecondLevels.positive at u
  interval_cases z <;> simp +decide [flag,lo,hi,height,SecondLevels.bit] at g ⊢ <;> omega

theorem order (u : positive n) (z v : ℕ) :
    hi (reduce n) z ≤ lo (reduce n) v ↔ hi n z ≤ lo n v := by
  unfold SecondLevels.positive at u
  simp only [hi,lo,height,reduce]
  split_ifs <;> omega

theorem touch (u : positive n) (z v : ℕ) :
    hi (reduce n) z = lo (reduce n) v ↔ hi n z = lo n v := by
  unfold SecondLevels.positive at u
  simp only [hi,lo,height,reduce]
  split_ifs <;> omega

theorem length (u : positive n) (h : hi (reduce n) z ≤ lo (reduce n) z+3) :
    hi n z - lo n z = hi (reduce n) z - lo (reduce n) z := by
  unfold SecondLevels.positive at u
  simp only [hi,lo,height,reduce] at h ⊢
  split_ifs at h ⊢ <;> omega

def col (n : Span) (l i : ℤ) (z : ℕ) := boxAt (i,l+lo n z) 1 (hi n z-lo n z)

theorem membership (u : positive n) (b : bounded f) (a : encodes n l f A) (i : ℤ)
    (g : bar (f i) = true) (k j : ℤ) :
    (k,j) ∈ col n l i (f i) ↔ k = i ∧ (k,j) ∈ A := by
  obtain ⟨v,t⟩ := interval u (b i) g (j-l)
  have h := a i (j-l)
  rw [show l+(j-l) = j by omega,t] at h
  rw [col,RunEnergy.mem]
  dsimp only
  by_cases e : k = i
  · subst k
    simp only [true_and,h,Nat.cast_sub v.le]
    omega
  simp [e]

theorem within (u : positive n) (b : bounded f) (a : encodes n l f A) {r : ℕ}
    (L : ∀ i < x, f i = 0) (R : ∀ i > x+r, f i = 0) {i j : ℤ} (h : (i,j) ∈ A) :
    x ≤ i ∧ i ≤ x+r := by
  have t := (SecondLevels.support u b a i).mpr ⟨j,h⟩
  exact ⟨le_of_not_gt fun q => t (L _ q),le_of_not_gt fun q => t (R _ q)⟩

theorem one (u : positive n) (b : bounded f) (a : encodes n l f A)
    (L : ∀ i < x, f i = 0) (R : ∀ i > x+(↑(0:ℕ):ℤ), f i = 0) : vertical A := by
  rintro ⟨i,j⟩ h ⟨k,m⟩ d
  have t := within u b a L R h
  have s := within u b a L R d
  dsimp only
  omega

theorem two (u : positive n) (b : bounded f) (a : encodes n l f A)
    (L : ∀ i < x, f i = 0) (R : ∀ i > x+(↑(1:ℕ):ℤ), f i = 0)
    (g : bar (f x) = true) (k : bar (f (x+1)) = true) :
    A = col n l x (f x) ∪ col n l (x+1) (f (x+1)) := by
  ext ⟨i,j⟩
  rw [mem_union,membership u b a _ g,membership u b a _ k]
  constructor
  · intro h
    have t := within u b a L R h
    exact (show i = x ∨ i = x+1 by omega).imp (fun e => ⟨e,h⟩) (fun e => ⟨e,h⟩)
  · rintro (h|h) <;> exact h.2

theorem four (u : positive n) (b : bounded f) (a : encodes n l f A)
    (L : ∀ i < x, f i = 0) (R : ∀ i > x+(↑(3:ℕ):ℤ), f i = 0)
    (g : bar (f x) = true) (k : bar (f (x+2)) = true)
    (h : f x = f (x+1)) (t : f (x+2) = f (x+3)) :
    A = (col n l x (f x) ∪ col n l (x+1) (f x)) ∪
      (col n l (x+2) (f (x+2)) ∪ col n l (x+3) (f (x+2))) := by
  ext ⟨i,j⟩
  have r := membership u b a (x+1) (by rwa [← h]) i j
  have s := membership u b a (x+3) (by rwa [← t]) i j
  rw [← h] at r
  rw [← t] at s
  rw [mem_union,mem_union,mem_union,membership u b a _ g,r,membership u b a _ k,s]
  constructor
  · intro e
    have d := within u b a L R e
    rcases (show i = x ∨ i = x+1 ∨ i = x+2 ∨ i = x+3 by omega) with q|q|q|q
    · exact .inl (.inl ⟨q,e⟩)
    · exact .inl (.inr ⟨q,e⟩)
    · exact .inr (.inl ⟨q,e⟩)
    · exact .inr (.inr ⟨q,e⟩)
  · rintro ((h|h)|(h|h)) <;> exact h.2

end Dipolar.SecondBars
