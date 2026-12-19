module

public import Lattice.RootMix

/-!
# Three-site reversals and the triangle defect of exit counts
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical ENNReal NNReal
open Lattice.OrderCost Lattice.SiteChange Lattice.LocalRule
open Lattice.RootOrder Lattice.RootSlices
open Lattice.RootBorel Lattice.RootBits
open scoped Pointwise
open Lattice.RootSelect Lattice.Crystal Lattice.ConvexSample Lattice.Rescale
open Lattice.ShiftTrace (cell_measurable sites_integrable cell_const)
open Lattice.RootMix
open Lattice.Sampling (volumeLoss)
open Lattice.Atoms (vec region)
namespace Lattice.TangentPath

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def drop (A : Finset G) (x y : G) : ℝ :=
  if x ∈ A ∧ y ∉ A then 1 else 0

def turn (p q r : Prop) : ℝ := if (p ↔ r) ∧ ¬ (p ↔ q) then 1 else 0

omit [AddCommGroup G] in
theorem triangle (A : Finset G) (x y z : G) :
    turn (x ∈ A) (y ∈ A) (z ∈ A) =
      drop A x y + drop A y z - drop A x z := by
  by_cases a : x ∈ A <;> by_cases b : y ∈ A <;> by_cases c : z ∈ A <;>
    simp [drop,turn,a,b,c]

theorem count (A : Finset G) (h : G) :
    (crossings A h : ℝ) = ∑ m ∈ A, if m+h ∉ A then (1:ℝ) else 0 := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem translate (A W : Finset G) (t h : G) (cover : ∀ m ∈ A, m-t ∈ W) :
    ∑ m ∈ W, drop A (m+t) (m+t+h) = (crossings A h : ℝ) := by
  let P := W.filter fun m => m+t ∈ A
  have eq : ∑ m ∈ W, drop A (m+t) (m+t+h) =
      ∑ m ∈ P, if m+t+h ∉ A then (1:ℝ) else 0 := by
    rw [show P = W.filter (fun m => m+t ∈ A) from rfl,Finset.sum_filter]
    exact Finset.sum_congr rfl fun m _ => by simp [drop,ite_and]
  rw [eq,count]
  apply Finset.sum_bij' (fun m _ => m+t) (fun y _ => y-t)
  · exact fun _ a => (Finset.mem_filter.mp a).2
  · intro y a
    exact Finset.mem_filter.mpr ⟨cover _ a,by simpa using a⟩
  · exact fun _ _ => add_sub_cancel_right _ _
  · exact fun _ _ => sub_add_cancel _ _
  · intro _ _
    rfl

theorem bound (A V : Finset G) (i j : G) :
    ∑ m ∈ V, turn (m ∈ A) (m+i ∈ A) (m+(i+j) ∈ A) ≤
      (crossings A i : ℝ) + crossings A j - crossings A (i+j) := by
  let W := V ∪ A ∪ A.image (fun y => y-i)
  have sub : V ⊆ W := fun _ h => Finset.mem_union.mpr
    (Or.inl (Finset.mem_union.mpr (Or.inl h)))
  have zero : ∀ m ∈ A, m-0 ∈ W := fun m h => by simp [W,h]
  have shift : ∀ m ∈ A, m-i ∈ W := fun m h =>
    Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ h))
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub (fun m _ _ =>
    show 0 ≤ turn (m ∈ A) (m+i ∈ A) (m+(i+j) ∈ A) from by
      unfold turn; split <;> norm_num)).trans ?_
  have e (m : G) : turn (m ∈ A) (m+i ∈ A) (m+(i+j) ∈ A) =
      drop A (m+0) (m+0+i) + drop A (m+i) (m+i+j) - drop A (m+0) (m+0+(i+j)) := by
    simpa only [add_zero,add_assoc] using triangle A m (m+i) (m+(i+j))
  rw [Finset.sum_congr rfl (fun m _ => e m),Finset.sum_sub_distrib,Finset.sum_add_distrib,
    translate A W 0 i zero,translate A W i j shift,translate A W 0 (i+j) zero]

#print axioms bound

end Lattice.TangentPath
