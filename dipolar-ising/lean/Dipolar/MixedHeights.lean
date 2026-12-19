module

public import Dipolar.MixedStripe

/-!
# Unit jumps and exact vertical redistribution
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary
open Dipolar.FiniteChange
open Dipolar.FirstBand (s)
open Dipolar.OrdinaryTie (phase)
open Dipolar.RectangleFlip (reversal)
open Dipolar.MixedBudget (Weights valid Pays signal)
open Dipolar.LocalTriangle (localCost test axial)
open scoped Classical
open Dipolar.MixedAxis (reserve turn fee)
open Dipolar.MixedTile (tile)
open Thermal.Mixed (Row)
open Dipolar.MixedStripe (diff row heights columns widen extend)
namespace Dipolar.MixedHeights

def energy (y : Config) (Y : Finset ℤ) (i : ℤ) (r : ℕ) :=
  ∑ j ∈ Y, diff y i j (r+1)^2

variable {A : Finset Site} {y : Config} {w r N : ℕ} {i j : ℤ}

theorem outside (p : 0 < w) (v : reversal (phase w) y A) (b : r ≤ N)
    (g : j ∉ extend A N) : diff y i j r = 0 := by
  by_contra a
  exact g (MixedStripe.rows p v (s:=0) b (by simpa using a))

theorem shift_sum (p : 0 < w) (v : reversal (phase w) y A) (b : r+1 ≤ N) (i : ℤ) :
    (∑ j ∈ extend A N, diff y i (j+1) r ^ 2) = ∑ j ∈ extend A N, diff y i j r ^ 2 := by
  have e := (Equiv.addRight (1:ℤ)).tsum_eq (fun j => diff y i j r ^ 2)
  simp only [Equiv.coe_addRight] at e
  have l (j : ℤ) (a : j ∉ extend A N) : diff y i (j+1) r = 0 := by
    by_contra u
    exact a (MixedStripe.rows p v b (by simpa using u))
  rwa [tsum_eq_sum (s:=extend A N) (fun j a => by simp [l j a]),
    tsum_eq_sum (s:=extend A N) (fun j a => by rw [outside p v (by omega) a];norm_num)] at e

theorem exact_turn (y : Config) (i j : ℤ) (r : ℕ) :
    turn r (shift (i,j) y) =
      2 * (diff y i j 1 ^ 2 + diff y i (j+1) r ^ 2 - diff y i j (r+1) ^ 2) := by
  simp only [MixedStripe.square,turn,test,spin_shift,zero_add,Prod.mk_add_mk,
    add_comm (1:ℤ) j,Nat.cast_add,Nat.cast_one,add_comm ((r:ℤ)+1) j]
  rw [show j+1+(r:ℤ) = j+(r+1:ℤ) by omega]
  ring

theorem count (p : 0 < w) (v : reversal (phase w) y A) (b : r+2 ≤ N) (i : ℤ) :
    (∑ j ∈ extend A N, turn (r+1) (shift (i,j) y)) =
      2 * Thermal.Mixed.defect (energy y (extend A N) i) r := by
  simp only [exact_turn,← mul_sum,sum_sub_distrib,sum_add_distrib,shift_sum p v b,
    Thermal.Mixed.defect,energy]

theorem positive (p : 0 < w) (v : reversal (phase w) y A) (b : r+2 ≤ N) (i : ℤ) :
    0 ≤ Thermal.Mixed.defect (energy y (extend A N) i) r := by
  have l := sum_nonneg (s:=extend A N) (fun j _ =>
    MixedAxis.turn_nn (r+1) (shift (i,j) y))
  rw [count p v b] at l
  linarith

theorem jump (p : 0 < w) (v : reversal (phase w) y A) (b : 1 ≤ N)
    (h : i ∈ columns A) : 2 ≤ energy y (extend A N) i 0 := by
  let S := (heights A).filter (fun j => (i,j) ∈ A)
  have m (j : ℤ) : j ∈ S ↔ (i,j) ∈ A := by
    unfold S;rw [mem_filter]
    exact and_iff_right_of_imp (fun a => mem_image.mpr ⟨_,a,rfl⟩)
  have e : S.Nonempty := by
    obtain ⟨⟨a,j⟩,t,rfl⟩ := mem_image.mp h
    exact ⟨j,(m _).mpr t⟩
  obtain ⟨l,k,d⟩ := exists_min_image S id e
  obtain ⟨t,g,u⟩ := exists_max_image S id e
  have a : l ≤ t := d t g
  have f : (i,l-1) ∉ A := fun h => (show ¬ l ≤ l-1 by omega) (d _ ((m _).mpr h))
  have q : (i,t+1) ∉ A := fun h => (show ¬ t+1 ≤ t by omega) (u _ ((m _).mpr h))
  have L := (m l).mp k
  have R := (m t).mp g
  have H : ({l-1,t} : Finset ℤ) ⊆ extend A N := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨by simpa using MixedStripe.below L b,by simpa using MixedStripe.below R (Nat.zero_le N)⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun j => diff y i j (0+1)^2)
    H (fun _ _ _ => sq_nonneg _))
  rw [sum_pair (by omega : l-1 ≠ t)]
  norm_num [MixedStripe.square,SecondWitness.same p v f,SecondWitness.same p v q,
    SecondWitness.opposite p v L,SecondWitness.opposite p v R,WallProfile.square]

end Dipolar.MixedHeights
