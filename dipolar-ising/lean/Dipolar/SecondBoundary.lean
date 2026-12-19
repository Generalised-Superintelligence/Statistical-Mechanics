module

public import Dipolar.SecondWitness

/-!
# Two rows of boundary charges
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
namespace Dipolar.SecondBoundary

variable {A : Finset Site} {y : Config} {i j e : ℤ}

def clear (y : Config) := ∀ k : Site, isolated (center 2) (shift k y) < 4

theorem jump (x : Config) (u v : Site) (h : spin 0 x = -spin u x) (k : spin v x = -spin u x) :
    test (-1) u v x = 4 := by
  rw [test,h,k]
  simp only [neg_mul,mul_neg,spin_sq]
  norm_num

theorem band (i : ℤ) :
    run 2 (i+1) = run 2 i ∨ run 2 (i-1) = run 2 i := by
  norm_num [run]
  split_ifs <;> norm_num <;> omega

theorem adjacent (v : reversal (phase 2) y A) (h : (i,j) ∈ A) (c : clear y) :
    ∃ i' : ℤ, i ≠ i' ∧ (i',j) ∈ A := by
  by_contra! g
  have t (z : ℤ) (a : z ≠ i) := same (by decide : 0 < 2) v (g z a.symm)
  have f (k : ℤ) : Htest (shift (k,j) y) < 4 := by
    have a := c (k+1,j)
    have b := (le_add_of_nonneg_right (vn (shift (center 2).vertical
      (shift (k+1,j) y)))).trans_lt (show Htest _ + _ < _ from a)
    simpa [center,shift_add,Prod.mk_add_mk] using b
  have d (k : ℤ) (a : spin (k,j) y = -spin (k+1,j) y)
      (b : spin (k+2,j) y = -spin (k+1,j) y) : False := by
    have r : Htest (shift (k,j) y) = 4 := by
      apply jump <;> simp only [spin_shift,Prod.mk_add_mk,zero_add,add_comm _ k] <;> assumption
    exact (f k).ne r
  rcases band i with a|a
  · apply d i
    · rw [opposite (by decide) v h,t _ (by omega),a]
    rw [t _ (by omega),t _ (by omega),(wall i).1,a]
  · apply d (i-2)
    · rw [show i-2+1 = i-1 by omega,t _ (by omega),t _ (by omega),(wall i).2.1,a]
    rw [show i-2+1 = i-1 by omega,sub_add_cancel,opposite (by decide) v h,t _ (by omega),a]

theorem inward (v : reversal (phase 2) y A) (h : (i,j) ∈ A) (c : clear y)
    (r : e = 1 ∨ e = -1) (k : ∀ p ∈ A, 0 ≤ (p.2-j)*e) : (i,j+e) ∈ A := by
  by_contra g
  have f : (i,j-e) ∉ A := by
    intro b
    have a := k (i,j-e) b
    rcases r with rfl|rfl <;> norm_num at a
  have a := same (by decide : 0 < 2) v f
  have b := same (by decide : 0 < 2) v g
  have u : Vtest (shift (center 2).vertical (shift (i,j) y)) = 4 := by
    apply jump <;> simp only [center,spin_shift,zero_add,Prod.mk_add_mk,add_neg_cancel,
      show (2:ℤ)+ -1=1 by decide] <;>
      rw [opposite (by decide) v h,neg_neg] <;> rcases r with rfl|rfl <;>
      simp [sub_eq_add_neg,add_comm] at a b ⊢ <;> assumption
  have q := c (i,j)
  rw [isolated,u] at q
  linarith only [q,hn (shift (center 2).horizontal (shift (i,j) y))]

theorem edge (v : reversal (phase 2) y A) (h : (i,j) ∈ A) (c : clear y)
    (r : e = 1 ∨ e = -1) (k : ∀ p ∈ A, 0 ≤ (p.2-j)*e) :
    ∃ F : Finset Site, F.card = 4 ∧ ∀ p ∈ F, 74 ≤ triangles (center 2) e (shift p y) := by
  obtain ⟨m,n,a⟩ := adjacent v h c
  have l : ∀ p ∈ A, -1 ≤ (p.2-j)*e := fun p b => le_trans (by norm_num) (k p b)
  have s : ∀ p ∈ A, -1 ≤ (p.2-(j+e))*e := by
    intro p b
    have u := k p b
    rcases r with rfl|rfl <;> linarith only [u]
  refine ⟨{(i,j),(m,j),(i,j+e),(m,j+e)},?_,?_⟩
  · have q : j ≠ j+e := by omega
    simp [q,n]
  intro p b
  simp only [mem_insert,mem_singleton] at b
  rcases b with rfl|rfl|rfl|rfl
  · exact witness_two v h l r
  · exact witness_two v a l r
  · exact witness_two v (inward v h c r k) s r
  exact witness_two v (inward v a c r k) s r

end Dipolar.SecondBoundary
