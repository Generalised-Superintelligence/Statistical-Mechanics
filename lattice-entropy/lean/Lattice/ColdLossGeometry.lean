module

public import Lattice.ColdLossCount

/-!
# Bounds and directional extrema of a finite closed block walk
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators InnerProductSpace
open Continuum.BlockRotation
open Continuum.Directions (Sphere)
open Lattice.Atoms Lattice.Crystal
namespace Lattice.ColdLoss

variable {ι G H : Type*} [AddCommGroup G] [NormedAddCommGroup H]

theorem offset_norm_le [DecidableEq ι] (f : G →+ H) (z : ι → G)
    (l : List (Finset ι)) (h : l.Pairwise Disjoint) (x v : G)
    (hv : v ∈ offsetList z l x) :
    ‖f v‖ ≤ ‖f x‖+∑ i ∈ used l, ‖f (z i)‖ := by
  induction l generalizing x with
  | nil =>
    simp [offsetList] at hv
    subst v
    simp [used]
  | cons b l ih =>
    rw [List.pairwise_cons] at h
    have e : used (b::l) = b ∪ used l := by ext i; simp [used_iff]
    have disj : Disjoint b (used l) := by
      refine Finset.disjoint_left.mpr fun i hi hj => ?_
      obtain ⟨k,hk,ik⟩ := used_iff.mp hj
      exact Finset.disjoint_left.mp (h.1 k hk) hi ik
    rw [e,Finset.sum_union disj]
    rw [offsetList,List.mem_cons] at hv
    rcases hv with t|t
    · rw [t]
      exact le_add_of_nonneg_right (by positivity)
    have k := ih h.2 (x+ColdWalk.step z b) t
    have m : ‖f (x+ColdWalk.step z b)‖ ≤ ‖f x‖+‖f (ColdWalk.step z b)‖ := by
      rw [map_add]
      exact norm_add_le _ _
    have n : ‖f (ColdWalk.step z b)‖ ≤ ∑ i ∈ b, ‖f (z i)‖ := by
      rw [ColdWalk.step,map_sum]
      exact norm_sum_le _ _
    linarith

theorem offset_levels (f : G →+ ℝ) (z : ι → G) (l : List (Finset ι)) (x : G) :
    (offsetList z l x).map f = ColdCumulant.levels (fun i => f (z i)) (f x) l := by
  induction l generalizing x with
  | nil =>
    simp [offsetList,Continuum.MarkedPartitions.levels]
  | cons b l ih =>
    change f x :: (offsetList z l (x+ColdWalk.step z b)).map f =
      (b::l).scanl (fun p s => Continuum.OrderedBlocks.shift (fun i => f (z i)) s p) (f x)
    rw [List.scanl_cons,ih]
    congr 1
    have e : f (x+ColdWalk.step z b) = Continuum.OrderedBlocks.shift (fun i => f (z i)) b (f x) := by
      rw [map_add,ColdWalk.step,map_sum,Continuum.OrderedBlocks.shift]
    rw [e]
    rfl

theorem mem_offsets (z : ι → G) (l : List (Finset ι)) (v : G) :
    v ∈ offsets z l ↔ v ∈ offsetList z l 0 :=
  List.mem_toFinset

variable {d : Type*}

def vecMap (d : Type*) : (d → ℤ) →+ EuclideanSpace ℝ d where
  toFun := vec
  map_zero' := by unfold vec; rw [map_zero]; rfl
  map_add' := by intro i j; unfold vec; rw [map_add]; rfl

variable [Fintype d]

def projection (u : Sphere (EuclideanSpace ℝ d)) : (d → ℤ) →+ ℝ where
  toFun := fun h => ⟪(u:EuclideanSpace ℝ d),vec h⟫_ℝ
  map_zero' := by
    rw [show vec (0 : d → ℤ) = 0 from (vecMap d).map_zero,inner_zero_right]
  map_add' := by
    intro i j
    rw [show vec (i+j) = vec i+vec j from (vecMap d).map_add i j,inner_add_right]

theorem peak_eq (z : ι → (d → ℤ)) (l : List (Finset ι))
    (u : Sphere (EuclideanSpace ℝ d)) :
    MultiLoss.peak (vectors z l) u = ColdCumulant.peak (fun i => projection u (z i)) l := by
  let f := projection u
  let k := fun i => f (z i)
  have e := offset_levels f z l 0
  rw [map_zero] at e
  change MultiLoss.maximum (vectors z l) (fun v => ⟪(u:EuclideanSpace ℝ d),v⟫_ℝ) =
    ColdCumulant.peak k l
  apply le_antisymm
  · refine MultiLoss.maximum_le _ _ (ColdCumulant.peak_nonneg _ _) ?_
    intro v hv
    obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp hv
    change f h ≤ _
    apply ColdCumulant.level_le_peak
    rw [← e]
    exact List.mem_map.mpr ⟨h,(mem_offsets z l h).mp hh,rfl⟩
  have j := ColdCumulant.peak_mem_levels k l
  rw [← e] at j
  obtain ⟨h,hh,q⟩ := List.mem_map.mp j
  rw [← q]
  change ⟪(u:EuclideanSpace ℝ d),vec h⟫_ℝ ≤
    MultiLoss.maximum (vectors z l) (fun v => ⟪(u:EuclideanSpace ℝ d),v⟫_ℝ)
  exact MultiLoss.le_maximum (vectors z l) _ (Finset.mem_image_of_mem vec ((mem_offsets z l h).mpr hh))

variable [Fintype ι] [DecidableEq ι]

theorem vector_norm (z : ι → (d → ℤ)) (l : List (Finset ι))
    (h : l ∈ partitions (Finset.univ : Finset ι))
    {v : EuclideanSpace ℝ d} (hv : v ∈ vectors z l) :
    ‖v‖ ≤ ∑ i, ‖vec (z i)‖ := by
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
  have e := offset_norm_le (vecMap d) z l ((member _ _).mp h).1 0 w
    ((mem_offsets z l w).mp hw)
  rw [map_zero,norm_zero,zero_add,(Finset.mem_filter.mp h).2] at e
  exact e

theorem vector_norm_sum (z : ι → (d → ℤ)) (l : List (Finset ι))
    (h : l ∈ partitions (Finset.univ : Finset ι)) :
    (∑ v ∈ vectors z l, ‖v‖) ≤ (l.length+1:ℝ)*(∑ i, ‖vec (z i)‖) := by
  calc
    _ ≤ ∑ _v ∈ vectors z l, (∑ i, ‖vec (z i)‖) :=
      Finset.sum_le_sum (fun _ hv => vector_norm z l h hv)
    _ = ((vectors z l).card:ℝ)*(∑ i, ‖vec (z i)‖) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (Finset.card_image_le.trans (offsets_card z l))

end Lattice.ColdLoss
