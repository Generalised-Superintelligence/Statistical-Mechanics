module

public import Dipolar.MixedRedistribution
public import Dipolar.SecondBudget

/-!
# The two-column lemma for the inverse-cube Hamiltonian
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
open Dipolar.MixedRedistribution (prices grid)
open Dipolar.RunEnergy (expense)
open Dipolar.SingleColumn (vertical)
open Dipolar.ColumnCriterion (Test)
open Dipolar.RunLength (E)
namespace Dipolar.MixedEstimate

variable {A D F : Finset Site} {y : Config} {B : Weights} {W : ℕ → ℝ}
  {h w : ℕ} {a b : ℤ}

theorem occupied (t : ¬ vertical A) : ∃ a ∈ columns A, ∃ b ∈ columns A, a ≠ b := by
  unfold vertical at t
  push Not at t
  obtain ⟨i,r,j,k,d⟩ := t
  exact ⟨_,mem_image_of_mem _ r,_,mem_image_of_mem _ k,d⟩

theorem local_bound (u : Admissible h B W) (x : Config) :
    prices B x + fee h B.N x + B.ρ * tile 1 1 x + MixedAxis.angles h x ≤
    localCost h x + signal B x := by
  have e : signal B x = B.ρ * tile 1 1 x + prices B x := rfl
  rw [e]
  linarith only [MixedAxis.bound u.short x]

theorem two_columns (k : w = h ∨ w = h+1) (t : ¬ vertical A)
    (u : Admissible h B W) (d : Pays h B) (v : reversal (phase w) y A)
    (D F : Finset Site) :
    score B W + B.ρ * (∑ i ∈ D, tile 1 1 (shift i y)) +
      (∑ i ∈ F, MixedAxis.angles h (shift i y)) ≤ expense w (s h) A := by
  have j := u.short
  have p : 0 < w := by omega
  obtain ⟨a,l,b,r,g⟩ := occupied t
  let L := grid A B ∪ D ∪ F
  have q : Agrees A (phase w) y := fun i e => not_ne_iff.mp (mt (v i).mp e)
  have z := MixedBudget.bound (by omega : 1 ≤ h) k u.sign d q L
  rw [RunEnergy.energy p q v] at z
  refine le_trans ?_ ((sum_le_sum (s:=L) (fun i _ => local_bound u (shift i y))).trans z)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum]
  refine add_le_add (add_le_add ((MixedRedistribution.both p v u l r g).trans ?_)
    (mul_le_mul_of_nonneg_left ?_ u.sign.1)) ?_
  · exact sum_le_sum_of_subset_of_nonneg (by unfold L;grind) fun _ _ _ =>
      add_nonneg (MixedRedistribution.nonneg u.sign _) (MixedAxis.fee_nn u.short _)
  · exact sum_le_sum_of_subset_of_nonneg (by unfold L;grind) fun _ _ _ => MixedTile.nonneg ..
  exact sum_le_sum_of_subset_of_nonneg (by unfold L;grind) fun _ _ _ => MixedAxis.angles_nn ..

theorem basic (k : w = h ∨ w = h+1) (t : ¬ vertical A)
    (u : Admissible h B W) (d : Pays h B) : score B W ≤ expense w (s h) A := by
  simpa using two_columns k t u d (SecondBudget.realization w A) ∅ ∅

theorem test (p : 3 ≤ h) (u : Admissible h B W) (d : Pays h B)
    (e : E h (s h) < score B W) : Test h := by
  have f (w : ℕ) (k : w = h ∨ w = h+1) :
      RunCatalog.Cut w (s h) (ColumnCriterion.Cutoff h w) := by
    intro A _ a
    rw [ColumnCriterion.Cutoff,ite_eq_right (by omega : h ≠ 2)] at a
    by_contra b
    exact e.not_ge ((basic k b u d).trans a)
  exact ⟨f _ (.inl rfl),f _ (.inr rfl)⟩

end Dipolar.MixedEstimate
