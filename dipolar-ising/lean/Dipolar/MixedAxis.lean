module

public import Dipolar.ColumnCriterion
public import Thermal.Mixed

/-!
# Vertical penalties available at each distance
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary
open Dipolar.FiniteChange
open Dipolar.FirstBand (s)
open Dipolar.OrdinaryTie (phase)
open Dipolar.RectangleFlip (reversal)
open Dipolar.HermiteWeights Dipolar.TriangleLift
open Dipolar.LocalTriangle (localCost test axial)
open scoped Classical
namespace Dipolar.MixedAxis

def reserve (h j : ℕ) := balance h (TriangleLift.split h) (step j)
def turn (i : ℕ) (x : Config) := test (-1) (0,1) (0,(i:ℤ)+1) x
def fee (h N : ℕ) (x : Config) :=
  ∑ j ∈ range N, reserve h (j+1) * turn (j+1) x

def angles (h : ℕ) (x : Config) :=
  ∑ i ∈ long h, H h i * LocalTriangle.planar
    (small (TriangleLift.split h) i) (TriangleLift.split h i) x

variable {h N i : ℕ}

theorem pos (h : ℕ) (a : i ∈ Ico 1 h) : 0 ≤ reserve h i := AllTails.dominates h i a

theorem turn_nn (i : ℕ) (x : Config) : 0 ≤ turn i x :=
  LocalTriangle.test_nn (.inr rfl) _ _ _

theorem angles_nn (h : ℕ) (x : Config) : 0 ≤ angles h x := by
  exact sum_nonneg fun i hi => mul_nonneg
    (HermiteWeights.positive _ (by have := (mem_Ico.mp hi).1;omega))
    (div_nonneg (add_nonneg (LocalTriangle.test_nn (.inl rfl) _ _ _)
      (LocalTriangle.test_nn (.inl rfl) _ _ _)) (by norm_num))

theorem fee_nn (a : N < h) (x : Config) : 0 ≤ fee h N x := by
  refine sum_nonneg fun j t => mul_nonneg (pos _ ?_) (turn_nn _ _)
  rw [mem_Ico]
  have := mem_range.mp t
  omega

theorem layers_sum (h : ℕ) (x : Config) :
    balance h (TriangleLift.split h) (fun i => axial i x) =
      ∑ j ∈ Ico 1 h, reserve h j * LocalTriangle.change j x := by
  have d (i : ℕ) (a : i ∈ short h) : axial i x =
      ∑ j ∈ Ico 1 h, step j i * LocalTriangle.change j x := by
    rw [layers (fun i => axial i x) (LocalTriangle.axial_one x) a]
    simp only [axial,sum_range_succ,add_sub_cancel_left]
  unfold reserve balance
  simp only [sub_mul,sum_sub_distrib,sum_mul]
  congr 1
  · rw [sum_comm (s := Ico 1 h)]
    refine sum_congr rfl fun i hi => ?_
    rw [d i hi,mul_sum]
    exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  · rw [sum_comm (s := Ico 1 h)]
    refine sum_congr rfl fun i hi => ?_
    rw [d _ (legal h i hi).1,d _ (legal h i hi).2,← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem bound (a : N < h) (x : Config) : fee h N x + angles h x ≤ localCost h x := by
  rw [localCost,layers_sum]
  refine add_le_add ?_ le_rfl
  have e : fee h N x = ∑ j ∈ Ico 1 (N+1), reserve h j * turn j x := by
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel]
    simp only [fee,Nat.add_comm 1]
  rw [e]
  refine le_trans (sum_le_sum (g:=fun j => reserve h j * LocalTriangle.change j x) ?_)
    (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right a) ?_)
  · intro j g
    have e : j ∈ Ico 1 h := Ico_subset_Ico_right a g
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (LocalTriangle.test_nn (.inr rfl) _ _ _)) (pos h e)
  · intro j g _
    exact mul_nonneg (pos h g) (add_nonneg (LocalTriangle.test_nn (.inr rfl) _ _ _)
      (turn_nn _ _))

end Dipolar.MixedAxis
