module

public import Lattice.TangentPath
public import Lattice.RootIdentity

/-!
# The two neighbors involved in inserting a site into a crossing count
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
open Lattice.TangentPath
namespace Lattice.TangentStep

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def countAt (h : G) (A : Finset G) := (crossings A h : ℝ)

def change (h : G) (S : Set G) : ℝ :=
  (if h ∈ S then 0 else 1) - if -h ∈ S then 1 else 0

theorem insert_one {h : G} (ne : h ≠ 0) (A : Finset G) (x : G) (out : x ∉ A) :
    SiteChange.cost (countAt h) A x = change h (view x A) := by
  have id (y) : (if y+h ∉ insert x A then (1:ℝ) else 0) =
      (if y+h ∉ A then 1 else 0) - (if y = x-h then 1 else 0) := by
    by_cases e : y+h = x
    · rw [← eq_sub_iff_add_eq] at e
      simp [e,out]
    · simp [e,eq_sub_iff_add_eq]
  rw [SiteChange.cost,countAt,countAt,count,count,Finset.sum_insert out,
    Finset.sum_congr rfl (fun y _ => id y),Finset.sum_sub_distrib,Finset.sum_ite_eq']
  simp only [change,view,mem_ofPred_eq,Finset.mem_insert,add_eq_left,ne,false_or,
    ← sub_eq_add_neg]
  by_cases a : x+h ∈ A <;> simp only [a,not_true_eq_false,not_false_eq_true,
    ite_false,ite_true] <;> ring

def rule {h : G} (ne : h ≠ 0) : Rule (countAt h) where
  γ := change h
  K := 1
  k0 := zero_le_one
  capped := by intro P; unfold change; split_ifs <;> norm_num
  finite := insert_one ne
  stable := by
    intro ε e
    refine ⟨{h,-h},fun A B eq => ?_⟩
    simp only [change,eq h (by simp),eq (-h) (by simp),sub_self,abs_zero,e.le]

variable {d : Type*} [Fintype d] [LinearOrder d] {h : d → ℤ} {φ : Height d}

theorem opposite (ne : h ≠ 0) : -h ∈ lower φ ↔ h ∉ lower φ := by
  have shift := rooted φ h (-h)
  rw [add_neg_cancel] at shift
  have diff : key φ h ≠ key φ 0 := fun e => ne (injective _ e)
  rw [← shift]
  exact ⟨fun w => not_lt_of_ge w.le,fun w => (le_of_not_gt w).lt_of_ne diff.symm⟩

theorem vacant (ne : h ≠ 0) (ψ : Height d) : (rule ne).γ (lower ψ) = 0 := by
  change change h (lower ψ) = 0
  rw [change,opposite ne]
  split_ifs <;> simp_all

theorem vanishes (ne : h ≠ 0) (transverse : φ h ≠ 0) {A : Set (d → ℤ)}
    (order : RootProfile.Ordered φ A) :
    RootIdentity.increment (rule ne) φ A = 0 := by
  rw [RootIdentity.increment,vacant]
  split
  · rename_i a
    change change h (lower φ ∩ A) - 0 = 0
    have exactH {i : d → ℤ} (n : φ i ≠ 0) : i ∈ lower φ ∩ A ↔ i ∈ lower φ :=
      ⟨And.left, fun w => ⟨w,order _ _ (by
        rw [map_zero]; exact (RootIdentity.below w).lt_of_ne n) a⟩⟩
    simp only [change,exactH transverse,exactH (show φ (-h) ≠ 0 by simpa),
      sub_zero]
    exact vacant ne φ
  · rfl

#print axioms vanishes

end Lattice.TangentStep
