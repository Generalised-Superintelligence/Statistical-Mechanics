module

public import Dipolar.MixedWeights

/-!
# A lower bound independent of the extent of the change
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
open Dipolar.MixedHeights (energy)
open Dipolar.MixedWeights (Admissible score charge)
namespace Dipolar.MixedRedistribution

def D (y : Config) (Y : Finset ℤ) (a b : ℤ) (j : ℕ) :=
  energy y Y a j + energy y Y b j

def prices (B : Weights) (x : Config) :=
  ∑ j ∈ range B.N, charge B (j+1) x

def grid (A : Finset Site) (B : Weights) :=
  widen A B.K ×ˢ extend A (B.N+1)

variable {A : Finset Site} {y : Config} {B : Weights} {W : ℕ → ℝ}
  {h w j : ℕ} {a b : ℤ} {Y : Finset ℤ}

theorem defect (y : Config) (Y : Finset ℤ) (a b : ℤ) (j : ℕ) :
    Thermal.Mixed.defect (D y Y a b) j =
      Thermal.Mixed.defect (energy y Y a) j + Thermal.Mixed.defect (energy y Y b) j := by
  unfold D Thermal.Mixed.defect
  ring

theorem total (p : 0 < w) (v : reversal (phase w) y A) (B : Weights) (h : ℕ) (a : ℤ) :
    (∑ j ∈ range B.N, 2 * reserve h (j+1) *
      Thermal.Mixed.defect (energy y (extend A (B.N+1)) a) j) =
    ∑ l ∈ extend A (B.N+1), fee h B.N (shift (a,l) y) := by
  unfold fee
  rw [sum_comm (s:=extend A (B.N+1))]
  refine sum_congr rfl fun j e => ?_
  have z := mem_range.mp e
  rw [← mul_sum,MixedHeights.count p v (by omega : j+2 ≤ B.N+1)]
  ring

theorem pair (p : 0 < w) (v : reversal (phase w) y A)
    (u : Admissible h B W) (l : a ∈ columns A) (r : b ∈ columns A) (d : a ≠ b) :
    (∑ j ∈ range B.N, 2 * reserve h (j+1) *
      Thermal.Mixed.defect (D y (extend A (B.N+1)) a b) j) ≤
    ∑ i ∈ grid A B, fee h B.N (shift i y) := by
  let g := fun i : ℤ => ∑ t ∈ extend A (B.N+1), fee h B.N (shift (i,t) y)
  simp only [defect,mul_add,sum_add_distrib,total p v,grid,sum_product]
  have s : ({a,b} : Finset ℤ) ⊆ widen A B.K := by
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨MixedStripe.covered l _,MixedStripe.covered r _⟩
  change g a + g b ≤ ∑ i ∈ widen A B.K, g i
  rw [← sum_pair d]
  exact sum_le_sum_of_subset_of_nonneg s fun _ _ _ => sum_nonneg fun _ _ =>
    MixedAxis.fee_nn u.short _

theorem both (p : 0 < w) (v : reversal (phase w) y A)
    (u : Admissible h B W) (l : a ∈ columns A) (r : b ∈ columns A) (d : a ≠ b) :
    score B W ≤ ∑ i ∈ grid A B, (prices B (shift i y)+fee h B.N (shift i y)) := by
  let Y := extend A (B.N+1)
  let M := fun j => ∑ i ∈ grid A B, charge B (j+1) (shift i y)
  have k : 4 ≤ D y Y a b 0 := by
    unfold D Y
    linarith only [MixedHeights.jump p v (Nat.succ_pos B.N) l,
      MixedHeights.jump p v (Nat.succ_pos B.N) r]
  have g (j : ℕ) (e : j ∈ range B.N) : 0 ≤ Thermal.Mixed.defect (D y Y a b) j := by
    have t : j+2 ≤ B.N+1 := by have := mem_range.mp e;omega
    rw [defect]
    exact add_nonneg (MixedHeights.positive p v t _) (MixedHeights.positive p v t _)
  have c (j : ℕ) (e : j ∈ range B.N) : W (j+1) * D y Y a b j ≤ M j := by
    unfold M grid;rw [sum_product]
    exact MixedWeights.across u d p v _ j e
  have t := Thermal.Mixed.two_columns (D y Y a b) (fun j => W (j+1))
    (fun j => reserve h (j+1)) M B.N k u.pos c g u.budget
  rw [sum_add_distrib]
  unfold prices
  rw [sum_comm]
  exact t.trans (add_le_add le_rfl (pair p v u l r d))

theorem nonneg (b : valid B) (x : Config) : 0 ≤ prices B x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (b.2 ..) (MixedTile.nonneg ..)

end Dipolar.MixedRedistribution
