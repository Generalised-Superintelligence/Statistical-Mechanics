module

public import Lattice.ColdWalkSplit
public import Lattice.ColdCumulant

/-!
# Finite displacement families associated with closed block walks
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Continuum.BlockRotation
namespace Lattice.ColdLoss

variable {ι G : Type*} [AddCommGroup G]

def offsetList (z : ι → G) : List (Finset ι) → G → List G
  | [], x => [x]
  | b :: l, x => x :: offsetList z l (x+ColdWalk.step z b)

def offsets (z : ι → G) (l : List (Finset ι)) : Finset G :=
  (offsetList z l 0).toFinset

def retained (A : Finset G) (z : ι → G) (l : List (Finset ι)) : Finset G :=
  A.filter (fun i => ∀ v ∈ offsets z l, i+v ∈ A)

def failed (A : Finset G) (z : ι → G) (l : List (Finset ι)) : Finset G :=
  A.filter (fun i => ∃ v ∈ offsets z l, i+v ∉ A)

def lossCount (A : Finset G) (z : ι → G) (l : List (Finset ι)) : ℝ :=
  (A.card:ℝ) - (retained A z l).card

theorem failed_eq (A : Finset G) (z : ι → G) (l : List (Finset ι)) :
    failed A z l = A \ retained A z l := by
  ext i
  simp [failed,retained]
  tauto

theorem lossCount_eq (A : Finset G) (z : ι → G) (l : List (Finset ι)) :
    lossCount A z l = ((failed A z l).card:ℝ) := by
  have h : retained A z l ⊆ A := Finset.filter_subset _ _
  rw [lossCount,failed_eq,Finset.card_sdiff_of_subset h,Nat.cast_sub (Finset.card_le_card h)]

theorem lossCount_nonneg (A : Finset G) (z : ι → G) (l : List (Finset ι)) :
    0 ≤ lossCount A z l := by rw [lossCount_eq]; positivity

theorem origin_mem (z : ι → G) (l : List (Finset ι)) (x : G) :
    x ∈ offsetList z l x := by
  cases l <;> simp [offsetList]

theorem offsetList_length (z : ι → G) (l : List (Finset ι)) (x : G) :
    (offsetList z l x).length = l.length+1 := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih => simp [offsetList,ih]

theorem offsets_card (z : ι → G) (l : List (Finset ι)) :
    (offsets z l).card ≤ l.length+1 := by
  exact (List.toFinset_card_le _).trans_eq (offsetList_length z l 0)

theorem offsetList_add (z : ι → G) (l : List (Finset ι)) (x a : G) :
    offsetList z l (a+x) = (offsetList z l x).map (fun v => a+v) := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih =>
    simp only [offsetList,List.map_cons,add_assoc]
    rw [ih]

theorem offsetList_translate (z : ι → G) (l : List (Finset ι)) (x : G) :
    offsetList z l x = (offsetList z l 0).map (fun v => x+v) := by
  simpa only [add_zero] using offsetList_add z l 0 x

def total (z : ι → G) (l : List (Finset ι)) := (l.map (ColdWalk.step z)).sum

theorem path_iff (A : Finset G) (z : ι → G) (l : List (Finset ι)) (x y : G) :
    (x ∈ A ∧ ColdWalk.path A z l x y) ↔
      (∀ v ∈ offsetList z l x, v ∈ A) ∧ y = x+total z l := by
  induction l generalizing x with
  | nil =>
    simp [offsetList,ColdWalk.path,total,eq_comm]
  | cons b l ih =>
    constructor
    · rintro ⟨hx,hs,hp⟩
      have j := (ih (x+ColdWalk.step z b)).mp ⟨hs,hp⟩
      refine ⟨?_,?_⟩
      · intro v hv
        rw [offsetList,List.mem_cons] at hv
        exact hv.elim (fun e => e ▸ hx) (j.1 v)
      simpa only [total,List.map_cons,List.sum_cons,← add_assoc] using j.2
    rintro ⟨h,e⟩
    have hx : x ∈ A := h x (origin_mem z _ _)
    have v : ∀ v ∈ offsetList z l (x+ColdWalk.step z b), v ∈ A :=
      fun v hv => h v (List.mem_cons_of_mem _ hv)
    have j : y = x+ColdWalk.step z b+total z l := by
      simpa only [total,List.map_cons,List.sum_cons,← add_assoc] using e
    have w := (ih (x+ColdWalk.step z b)).mpr ⟨v,j⟩
    exact ⟨hx,w.1,w.2⟩

theorem total_used [DecidableEq ι] (z : ι → G) (l : List (Finset ι)) (h : l.Pairwise Disjoint) :
    total z l = ∑ i ∈ used l, z i := by
  induction l with
  | nil => simp [total,used]
  | cons b l ih =>
    rw [List.pairwise_cons] at h
    have e : used (b::l) = b ∪ used l := by
      ext i
      simp [used_iff]
    have disj : Disjoint b (used l) := by
      refine Finset.disjoint_left.mpr fun i hi hj => ?_
      obtain ⟨k,hk,ik⟩ := used_iff.mp hj
      exact Finset.disjoint_left.mp (h.1 k hk) hi ik
    rw [e,Finset.sum_union disj]
    change ColdWalk.step z b + total z l = _
    rw [ih h.2]
    rfl

theorem total_partition [Fintype ι] [DecidableEq ι] (z : ι → G) (l : List (Finset ι))
    (h : l ∈ partitions (Finset.univ : Finset ι)) :
    total z l = ∑ i, z i := by
  rw [total_used z l ((member _ _).mp h).1,(Finset.mem_filter.mp h).2]

theorem retained_path [Fintype ι] [DecidableEq ι] (A : Finset G) (z : ι → G)
    (l : List (Finset ι)) (h : l ∈ partitions (Finset.univ : Finset ι))
    (c : ∑ i, z i = 0) :
    retained A z l = A.filter (fun x => ColdWalk.path A z l x x) := by
  ext x
  rw [Finset.mem_filter,path_iff,total_partition z l h,c,add_zero]
  simp only [and_true]
  rw [offsetList_translate]
  constructor
  · intro h v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    exact (Finset.mem_filter.mp h).2 w (List.mem_toFinset.mpr hw)
  intro h
  have hx := origin_mem z l x
  rw [offsetList_translate] at hx
  refine Finset.mem_filter.mpr ⟨h x hx,?_⟩
  intro v hv
  exact h _ (List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩)

end Lattice.ColdLoss
