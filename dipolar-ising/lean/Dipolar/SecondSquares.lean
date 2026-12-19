module

public import Dipolar.SecondRectangle

/-!
# The two offset squares stay above the narrow cutoff
-/

@[expose] public section
open Dipolar.SecondLevels (Span flag height bit)
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary
open Dipolar.OrdinaryTie (phase)
open Dipolar.PatternTable (run)
open Dipolar.RectangleFlip (boxAt)
open Dipolar.FirstBand (s)
open Dipolar.OpenHamiltonian (coupling exchange nearest)
open Dipolar.FlipEnergy (link)
open Dipolar.RunEnergy (expense U)
open Dipolar.SecondShapes (slab narrow wide)
open scoped Classical
open Dipolar.ExactPowers (power down scale)
open Dipolar.SecondOrdered (forward separate)
open Dipolar.StripLinks (distance radial)
namespace Dipolar.SecondSquares

def unit (p : Site) := down (distance p)+1

def offsets (x y : ℤ) (i j : ℕ) : Site := (x+i,y+j)

def debit (t : ℤ) :=
  ∑ i ∈ range 2, ∑ j ∈ range 2, ∑ k ∈ range 2, ∑ l ∈ range 2,
    unit (offsets 2 t k l - offsets 0 0 i j)

theorem checked {t : ℤ} (h : t = 2 ∨ t = -2) : debit t ≤ 1100000000 := by
  rcases h with rfl|rfl <;> decide +kernel

theorem point (p q : Site) (x : Config) (z : radiusSq (q-p) ≠ 1) :
    -(unit (q-p):ℝ) ≤ scale * link x (s 2) p q := by
  have h := (ExactPowers.enclosure (distance (q-p))).2
  rw [power,radial] at h
  change (scale:ℝ) * interaction (q-p) ≤ _ at h
  have t : 0 ≤ interaction (q-p) := Real.rpow_nonneg (by unfold radiusSq;positivity) _
  rw [link,coupling,exchange,ite_eq_right (mt (nearest _).mp z),sub_zero,unit,Nat.cast_add,Nat.cast_one]
  have k : 0 ≤ (scale:ℝ) * interaction (q-p) := mul_nonneg (by positivity) t
  unfold spin
  split_ifs <;> linarith

theorem slab_sum (x y : ℤ) (f : Site → ℝ) :
    ∑ p ∈ slab x y 2, f p = ∑ i ∈ range 2, ∑ j ∈ range 2, f (offsets x y i j) := by
  rw [slab,sum_union (separate (by omega) ..),forward,forward]
  norm_num [offsets,sum_range_succ]

variable {x y z : ℤ}

theorem estimate (h : y+2 = z ∨ z+2 = y) :
    -(110/100) ≤ ∑ p ∈ slab x y 2, ∑ q ∈ slab (x+2) z 2, link (phase 2) (s 2) p q := by
  have b : debit (z-y) ≤ 1100000000 := checked (by omega)
  have g : -(debit (z-y):ℝ) ≤ (scale:ℝ) *
      ∑ p ∈ slab x y 2, ∑ q ∈ slab (x+2) z 2, link (phase 2) (s 2) p q := by
    simp only [debit,Nat.cast_sum,slab_sum,← sum_neg_distrib,mul_sum]
    refine sum_le_sum fun i a => sum_le_sum fun j b => sum_le_sum fun k c => sum_le_sum fun l d => ?_
    simp only [mem_range] at a b c d
    have v : offsets 2 (z-y) k l - offsets 0 0 i j = offsets (x+2) z k l - offsets x y i j := by
      ext <;> simp only [offsets,Prod.fst_sub,Prod.snd_sub] <;> omega
    rw [v]
    refine point _ _ _ ?_
    simp only [offsets,radiusSq,Prod.fst_sub,Prod.snd_sub]
    have e : (1:ℝ) ≤ ((↑(x+2+k-(x+i):ℤ)):ℝ)^2 := by
      have a : (1:ℝ) ≤ ((↑(x+2+k-(x+i):ℤ)):ℝ) := by exact_mod_cast (show 1 ≤ x+2+k-(x+i) by omega)
      nlinarith
    have t : (z+(l:ℤ)-(y+j)) ≠ 0 := by omega
    linarith only [e,sq_pos_of_ne_zero (show (↑(z+(l:ℤ)-(y+j):ℤ):ℝ) ≠ 0 by exact_mod_cast t)]
  norm_num [scale] at g
  linarith only [g,show (debit (z-y):ℝ) ≤ 1100000000 by exact_mod_cast b]

theorem pair (p : x%2 = 0) (h : y+2 = z ∨ z+2 = y) :
    555/100 < expense 2 (s 2) (slab x y 2 ∪ slab (x+2) z 2) := by
  have d : Disjoint (slab x y 2) (slab (x+2) z 2) := by
    simp only [slab,disjoint_union_left,disjoint_union_right]
    exact ⟨⟨separate (by omega) ..,separate (by omega) ..⟩,
      ⟨separate (by omega) ..,separate (by omega) ..⟩⟩
  rw [RunEnergy.union d]
  linarith only [SecondRectangle.value p y (by decide : 0 < 2) (by decide : 2 ≤ 3),
    SecondRectangle.value (by omega : (x+2)%2 = 0) z (by decide : 0 < 2) (by decide : 2 ≤ 3),estimate (x:=x) h]

theorem narrow_cost {A : Finset Site} (a : narrow A) : 555/100 < expense 2 (s 2) A := by
  rcases a with ⟨x,y,r,p,t,b,rfl⟩|⟨x,y,z,p,h,rfl⟩
  · linarith only [SecondRectangle.value p y t b]
  exact pair p h

end Dipolar.SecondSquares
