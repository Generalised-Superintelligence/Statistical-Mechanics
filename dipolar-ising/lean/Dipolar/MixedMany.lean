module

public import Dipolar.MixedRank

/-!
# An energy bound for any prescribed number of occupied columns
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
open Dipolar.MixedRank (rate Decreasing)
namespace Dipolar.MixedMany

structure Scheme (h Q : ℕ) (B : Weights) (W : ℕ → ℝ) : Prop where
  short : B.N < h
  sign : valid B
  pos : ∀ j ∈ range B.N, 0 ≤ W (j+1)
  order : ∀ j ∈ range B.N, Decreasing B.K (fun i => B.c (i+1) (j+1))
  cap : ∀ j ∈ range B.N, W (j+1) * Q ≤ rate B.K Q (fun i => B.c (i+1) (j+1))
  budget : ∀ j ∈ range B.N, (∑ r ∈ range B.N with j < r, W (r+1)) ≤ 2 * reserve h (j+1)

def total (Q : ℕ) (B : Weights) (W : ℕ → ℝ) :=
  (2*Q:ℝ) * ∑ r ∈ range B.N, (r+1:ℝ) * W (r+1)

variable {A : Finset Site} {y : Config} {B : Weights} {W : ℕ → ℝ}
  {Q h w j : ℕ} {C : Finset ℤ}

theorem stripe (u : Scheme h Q B W) (k : j ∈ range B.N) (q : 0 < Q) (t : C.card = Q)
    (p : 0 < w) (v : reversal (phase w) y A) (l : ℤ) :
    W (j+1) * (∑ a ∈ C, diff y a l (j+1)^2) ≤
      ∑ i ∈ widen A B.K, charge B (j+1) (shift (i,l) y) := by
  have z := MixedRank.weighted (fun _ _ => u.sign.2 _ _) (u.order j k)
    (row p v (j+1) l) C (by omega) (W:=W (j+1)) (by rw [t];exact u.cap j k)
  refine le_trans z (le_of_eq ?_)
  unfold charge
  rw [sum_comm (s:=widen A B.K)]
  refine sum_congr rfl fun i e => ?_
  rw [MixedStripe.jump _ _ _ _ (mem_range.mp e),mul_sum]

theorem across (u : Scheme h Q B W) (q : 0 < Q) (t : C.card = Q)
    (p : 0 < w) (v : reversal (phase w) y A) (Y : Finset ℤ) (k : j ∈ range B.N) :
    W (j+1) * (∑ a ∈ C, energy y Y a j) ≤
      ∑ i ∈ widen A B.K, ∑ l ∈ Y, charge B (j+1) (shift (i,l) y) := by
  unfold energy
  rw [sum_comm,mul_sum,sum_comm (s:=widen A B.K)]
  exact sum_le_sum fun l _ => stripe u k q t p v l

theorem column (u : Scheme h Q B W) (p : 0 < w) (v : reversal (phase w) y A)
    (a : ℤ) (e : a ∈ columns A) :
    (∑ r ∈ range B.N, (r+1:ℝ) * W (r+1)) * 2 ≤
      (∑ r ∈ range B.N, W (r+1) * energy y (extend A (B.N+1)) a r) +
      ∑ l ∈ extend A (B.N+1), fee h B.N (shift (a,l) y) := by
  have d := MixedHeights.jump p v (Nat.succ_pos B.N) e
  have m : 0 ≤ ∑ r ∈ range B.N, (r+1:ℝ) * W (r+1) :=
    sum_nonneg fun i k => mul_nonneg (by positivity) (u.pos i k)
  refine (mul_le_mul_of_nonneg_left d m).trans ?_
  rw [← Thermal.Mixed.redistribute,← MixedRedistribution.total p v B]
  exact add_le_add le_rfl (sum_le_sum fun j e => mul_le_mul_of_nonneg_right (u.budget j e)
    (MixedHeights.positive p v (by have := mem_range.mp e;omega) _))

theorem lower (u : Scheme h Q B W) (q : 0 < Q) (t : C.card = Q) (c : C ⊆ columns A)
    (p : 0 < w) (v : reversal (phase w) y A) :
    total Q B W ≤ ∑ i ∈ grid A B, (prices B (shift i y)+fee h B.N (shift i y)) := by
  have z := sum_le_sum (s:=C) (fun a e => column u p v a (c e))
  rw [sum_const,nsmul_eq_mul,t,mul_comm _ (2:ℝ),← mul_assoc,mul_comm (Q:ℝ) 2,
    sum_add_distrib] at z
  refine z.trans ?_
  rw [sum_add_distrib,grid,sum_product,sum_product]
  apply add_le_add
  · unfold prices
    rw [sum_comm]
    simp_rw [← mul_sum]
    rw [sum_comm (s:=widen A B.K)]
    simp_rw [sum_comm (t:=range B.N)]
    simp_rw [sum_comm (s:=extend A (B.N+1))]
    exact sum_le_sum fun j k => across u q t p v _ k
  exact sum_le_sum_of_subset_of_nonneg (fun _ e => MixedStripe.covered (c e) _) fun _ _ _ =>
    sum_nonneg fun _ _ => MixedAxis.fee_nn u.short _

theorem bound (k : w = h ∨ w = h+1) (q : 0 < Q) (t : Q ≤ (columns A).card)
    (u : Scheme h Q B W) (d : Pays h B) : total Q B W ≤ expense w (s h) A := by
  obtain ⟨C,c,e⟩ := Finset.exists_subset_card_eq t
  have j := u.short
  have p : 0 < w := by omega
  let y := SecondBudget.flip w A
  have v := SecondBudget.realization w A
  have r : Agrees A (phase w) y := fun i f => not_ne_iff.mp (mt (v i).mp f)
  have z := MixedBudget.bound (by omega : 1 ≤ h) k u.sign d r (grid A B)
  rw [RunEnergy.energy p r v] at z
  apply le_trans (lower u q e c p v)
  refine le_trans (sum_le_sum ?_) z
  intro i _
  have f : signal B (shift i y) = B.ρ * tile 1 1 (shift i y) + prices B (shift i y) := rfl
  rw [f]
  linarith only [MixedAxis.bound j (shift i y), MixedAxis.angles_nn h (shift i y),
    mul_nonneg u.sign.1 (MixedTile.nonneg 1 1 (shift i y))]

end Dipolar.MixedMany
