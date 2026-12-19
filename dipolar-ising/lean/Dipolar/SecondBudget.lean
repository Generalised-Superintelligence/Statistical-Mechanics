module

public import Dipolar.SecondBoundary

/-!
# Fewer than ten marked plaquettes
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
open Dipolar.SecondBoundary (clear)
namespace Dipolar.SecondBudget

def flip (w : ℕ) (A : Finset Site) : Config := fun i => if i ∈ A then !phase w i else phase w i

def cheap (w : ℕ) (A : Finset Site) := 500 * expense w (s 2) A ≤ budget w

variable {w : ℕ} {A E I L U : Finset Site} {y : Config}

theorem realization (w : ℕ) (A : Finset Site) : reversal (phase w) (flip w A) A := by
  intro i
  by_cases a : i ∈ A <;> cases b : phase w i <;> simp [flip,a,b]

theorem coverage (k : w = 2 ∨ w = 3) (c : cheap w A) (v : reversal (phase w) y A)
    (u : Layout) (F : Finset Site) : ∑ i ∈ F, price u (shift i y) ≤ budget w := by
  have a : Agrees A (phase w) y := fun i t => not_ne_iff.mp (mt (v i).mp t)
  have t := SecondOrientation.bound u k a F
  rw [RunEnergy.energy (by omega) a v] at t
  exact t.trans c

def marks (y : Config) (E : Finset Site) := ∀ i ∈ E, corner (shift i y) ≠ 0

theorem count (k : w = 2 ∨ w = 3) (c : cheap w A) (v : reversal (phase w) y A)
    (h : marks y E) (b : ∀ i ∈ I, 4 ≤ isolated (center w) (shift i y))
    {l r : ℝ} (g : ∀ i ∈ L, l ≤ triangles (center w) 1 (shift i y))
    (d : ∀ i ∈ U, r ≤ triangles (center w) (-1) (shift i y)) :
    225 * (E.card:ℝ) + 390 * I.card + l * L.card + r * U.card ≤ budget w := by
  let F := E ∪ I ∪ (L ∪ U)
  have t := coverage k c v (center w) F
  have a := OrdinaryWitness.extend (show E ⊆ F by unfold F;grind)
    (f := fun i => defect (shift i y)) (fun _ => sq_nonneg _)
    (fun i e => OrdinaryWitness.unit _ (h i e))
  have x := OrdinaryWitness.extend (show I ⊆ F by unfold F;grind)
    (fun _ => is_nn ..) b
  have y' := OrdinaryWitness.extend (show L ⊆ F by unfold F;grind)
    (fun _ => tr_nn ..) g
  have z := OrdinaryWitness.extend (show U ⊆ F by unfold F;grind)
    (fun _ => tr_nn ..) d
  simp only [price,sum_add_distrib,← mul_sum] at t
  linarith only [a,x,y',z,t]

theorem few_two (n : A.Nonempty) (c : cheap 2 A) (v : reversal (phase 2) y A) (h : marks y E) :
    E.card < 10 := by
  obtain ⟨⟨i,j⟩,a,l⟩ := exists_min_image A Prod.snd n
  obtain ⟨⟨m,t⟩,b,r⟩ := exists_max_image A Prod.snd n
  change ∀ p ∈ A, j ≤ p.2 at l
  change ∀ p ∈ A, p.2 ≤ t at r
  have f : ∀ p ∈ A, 0 ≤ (p.2-j)*1 := fun p d => by simpa using l p d
  have g : ∀ p ∈ A, 0 ≤ (p.2-t)*(-1) := fun p d => by simpa using r p d
  by_contra! u
  have q : 10 ≤ (E.card:ℝ) := by exact_mod_cast u
  by_cases z : clear y
  · obtain ⟨L,x,p⟩ := SecondBoundary.edge v a z (.inl rfl) f
    obtain ⟨U,y',o⟩ := SecondBoundary.edge v b z (.inr rfl) g
    have k := count (.inl rfl) c v h (I:=∅) (by simp) p o
    norm_num [budget,x,y'] at k
    linarith only [q,k]
  unfold clear at z
  push Not at z
  obtain ⟨s,e⟩ := z
  have p := witness_two v a (fun i d => (by norm_num : (-1:ℤ) ≤ 0).trans (f i d)) (.inl rfl)
  have o := witness_two v b (fun i d => (by norm_num : (-1:ℤ) ≤ 0).trans (g i d)) (.inr rfl)
  have k := count (.inl rfl) c v h (I:={s}) (L:={(i,j)}) (U:={(m,t)})
    (by simpa) (l:=74) (r:=74) (by simpa) (by simpa)
  norm_num [budget] at k
  linarith only [q,k]

theorem few_three (n : A.Nonempty) (c : cheap 3 A) (v : reversal (phase 3) y A) (h : marks y E) :
    E.card < 10 := by
  obtain ⟨⟨i,j⟩,a,r⟩ := exists_max_image A Prod.snd n
  have p := witness_three v a r
  have k := count (.inr rfl) c v h (I:=∅) (L:={(i,j)}) (U:=∅)
    (by simp) (l:=30) (r:=0) (by simpa) (by simp)
  norm_num [budget] at k
  by_contra! u
  linarith only [k,show 10 ≤ (E.card:ℝ) by exact_mod_cast u]

theorem few (k : w = 2 ∨ w = 3) (n : A.Nonempty) (c : cheap w A) (v : reversal (phase w) y A)
    (h : marks y E) : E.card < 10 := by
  rcases k with rfl|rfl
  · exact few_two n c v h
  exact few_three n c v h

end Dipolar.SecondBudget
