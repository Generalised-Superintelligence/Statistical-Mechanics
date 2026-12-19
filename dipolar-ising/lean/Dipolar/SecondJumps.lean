module

public import Dipolar.SecondBudget

/-!
# At most two changes between successive occupied levels
-/

@[expose] public section
noncomputable section
open Real Dipolar.SecondPolynomial Dipolar.SecondData
open Finset MeasureTheory
open Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.Torus Dipolar.SpectralLaw Dipolar.FilterMoments Dipolar.Neighbours
open Dipolar.LocalTriangle (test planar localCost)
open Dipolar.OrdinaryWitness (corner)
open Dipolar.FirstBand (s)
open scoped Classical
open Dipolar.SecondPrice
open Dipolar.SecondOrientation
open Dipolar.OrdinaryTie (phase read)
open Dipolar.PatternTable (run)
open Dipolar.RectangleFlip (reversal)
open Dipolar.RunEnergy (expense)
open Dipolar.SecondWitness
open Dipolar.SecondBudget (cheap flip marks)
open Dipolar.StripeStrip (Mask row)
namespace Dipolar.SecondJumps

variable {w : ℕ} {A : Finset Site} {y : Config} {j : ℤ} {S : Finset ℤ}

theorem pair (a : 0 < w) (v : reversal (phase w) y A) (h : row A j ≠ row A (j+1)) :
    ∃ i k : ℤ, i ≠ k ∧ corner (shift (i,j) y) ≠ 0 ∧ corner (shift (k,j) y) ≠ 0 := by
  let u := fun x y' => CornerShape.change (phase w) y y' x
  have b : CornerShape.flat (phase w) := by
    rintro ⟨i,j⟩
    rw [OrdinaryWitness.corner_eq]
    simp [SparseCorners.mixed,read a]
  have f : SparseCorners.limited u (A.image Prod.snd) (A.image Prod.fst) := by
    intro i l m
    have g := (v (l,i)).mp ((CornerShape.present ..).mp m)
    exact ⟨mem_image_of_mem Prod.snd g,mem_image_of_mem Prod.fst g⟩
  have g : u j ≠ u (j+1) := by
    intro e
    apply h
    funext i
    simp only [row]
    congr 1
    rw [← v,← v,← CornerShape.present,← CornerShape.present]
    change (u j i ≠ 0) = (u (j+1) i ≠ 0)
    rw [e]
  obtain ⟨i,k,l,m,n⟩ := SparseCorners.pair f g
  have t (i : ℤ) (p : SparseCorners.mixed u j i ≠ 0) : corner (shift (i,j) y) ≠ 0 := by
    refine CornerShape.mark b _ ?_
    change SparseCorners.mixed (CornerShape.change (phase w) y) i j ≠ 0
    unfold SparseCorners.mixed at p ⊢
    unfold u at p
    exact fun e => p (by linarith only [e])
  exact ⟨i,k,l,t _ m,t _ n⟩

theorem accumulate (a : 0 < w) (v : reversal (phase w) y A)
    (h : ∀ j ∈ S, row A j ≠ row A (j+1)) :
    ∃ E : Finset Site, E.card = 2*S.card ∧ marks y E ∧ ∀ p ∈ E, p.2 ∈ S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp [marks]⟩
  | @insert j S n ih =>
    obtain ⟨E,e,r,t⟩ := ih (fun x p => h x (mem_insert_of_mem p))
    obtain ⟨i,k,g,m,u⟩ := pair a v (h _ (mem_insert_self ..))
    have x (i : ℤ) : (i,j) ∉ E := fun b => n (t _ b)
    refine ⟨insert (i,j) (insert (k,j) E),?_,?_,?_⟩
    · rw [card_insert_of_notMem (by simp [g,x]),card_insert_of_notMem (x k),e,
        card_insert_of_notMem n]
      omega
    · intro p hp
      simp only [mem_insert] at hp
      rcases hp with rfl|rfl|w
      · exact m
      · exact u
      exact r p w
    · intro p hp
      simp only [mem_insert] at hp ⊢
      rcases hp with rfl|rfl|w
      · exact .inl rfl
      · exact .inl rfl
      exact .inr (t p w)

theorem transitions (k : w = 2 ∨ w = 3) (n : A.Nonempty) (c : cheap w A)
    (h : ∀ j ∈ S, row A j ≠ row A (j+1)) : S.card ≤ 4 := by
  have v := SecondBudget.realization w A
  obtain ⟨E,e,r,_⟩ := accumulate (by omega) v h
  have q := SecondBudget.few k n c v r
  omega

theorem interior (k : w = 2 ∨ w = 3) (n : A.Nonempty) (c : cheap w A) :
    ∃ l r : ℤ, l ≤ r ∧ (∀ p ∈ A, l ≤ p.2 ∧ p.2 ≤ r) ∧
      ((Ico l r).filter (fun j => row A j ≠ row A (j+1))).card ≤ 2 := by
  obtain ⟨⟨i,l⟩,a,h⟩ := exists_min_image A Prod.snd n
  obtain ⟨⟨t,r⟩,b,g⟩ := exists_max_image A Prod.snd n
  change ∀ p ∈ A, l ≤ p.2 at h
  change ∀ p ∈ A, p.2 ≤ r at g
  have m : l ≤ r := h _ b
  refine ⟨l,r,m,fun p e => ⟨h _ e,g _ e⟩,?_⟩
  let J := (Ico l r).filter (fun j => row A j ≠ row A (j+1))
  have x : row A (l-1) ≠ row A (l-1+1) := by
    have u : (i,l-1) ∉ A := fun b => (show ¬ l ≤ l-1 by omega) (h _ b)
    exact fun e => by simpa [row,u,a] using congrFun e i
  have y : row A r ≠ row A (r+1) := by
    have u : (t,r+1) ∉ A := fun b => (show ¬ r+1 ≤ r by omega) (g _ b)
    exact fun e => by simpa [row,b,u] using congrFun e t
  have z : (insert (l-1) (insert r J)).card ≤ 4 := by
    apply transitions k n c
    intro j v
    simp only [mem_insert] at v
    rcases v with rfl|rfl|u
    · exact x
    · exact y
    exact (mem_filter.mp u).2
  rw [card_insert_of_notMem (by simp [J];omega),card_insert_of_notMem (by simp [J])] at z
  change J.card ≤ 2
  omega

end Dipolar.SecondJumps
