module

public import Continuum.MarkedPartitions

/-!
# Removing the cyclic factor in ordered partitions

The position of a marked label drops by one at every rotation,
except when it crosses the cut. Summing this identity over the finite
set of partitions replaces division by the number of blocks by a
restriction to partitions starting with the marked block.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
open Continuum.MarkedPartitions
namespace Continuum.BlockRotation

variable {ι : Type*} [DecidableEq ι] (s : Finset ι) (i : ι)

def used (l : List (Finset ι)) := l.toFinset.biUnion id
def partitions (s : Finset ι) := (chains s).filter (fun l => used l = s)
def complete (s : Finset ι) (l : List (Finset ι)) := (s \ used l) :: l

theorem used_iff {l : List (Finset ι)} {j : ι} :
    j ∈ used l ↔ ∃ b ∈ l, j ∈ b := by simp [used]

theorem member (l : List (Finset ι)) :
    l ∈ partitions s ↔ l.Pairwise Disjoint ∧
      (∀ b ∈ l, b.Nonempty ∧ b ⊆ s) ∧ ∀ j ∈ s, ∃ b ∈ l, j ∈ b := by
  rw [partitions,Finset.mem_filter,membership]
  constructor
  · rintro ⟨⟨h,q⟩,k⟩
    exact ⟨h,q,fun j a => used_iff.mp (k.symm ▸ a)⟩
  rintro ⟨h,q,k⟩
  refine ⟨⟨h,q⟩, Finset.Subset.antisymm ?_ (fun _ a => used_iff.mpr (k _ a))⟩
  intro j hj
  obtain ⟨b,v,w⟩ := used_iff.mp hj
  exact (q _ v).2 w

theorem perm {l t : List (Finset ι)} (h : l ∈ partitions s) (p : l.Perm t) :
    t ∈ partitions s := by
  obtain ⟨a,b,c⟩ := (member s l).mp h
  rw [member]
  exact ⟨a.perm p (fun e => e.symm),fun _ q => b _ (p.mem_iff.mpr q),
    fun j x => by obtain ⟨w,r,v⟩ := c j x; exact ⟨w,p.mem_iff.mp r,v⟩⟩

theorem sum_rotate (f : List (Finset ι) → ℝ) :
    ∑ l ∈ partitions s, f (l.rotate 1) = ∑ l ∈ partitions s, f l := by
  let e : List (Finset ι) ↪ List (Finset ι) := ⟨_, List.rotate_injective 1⟩
  have k : (partitions s).map e = partitions s := by
    apply Finset.map_eq_of_subset
    intro l h
    obtain ⟨t,q,rfl⟩ := Finset.mem_map.mp h
    exact perm s q (t.rotate_perm 1).symm
  exact (Finset.sum_map (partitions s) e f).symm.trans (by rw [k])

def starts (i : ι) (l : List (Finset ι)) : Prop := i ∈ l.headD ∅

instance (l : List (Finset ι)) : Decidable (starts i l) := by unfold starts; infer_instance

theorem marked_head {l : List (Finset ι)} (hi : i ∈ s) (h : l ∈ chains (s.erase i)) :
    complete s l ∈ partitions s ∧ starts i (complete s l) := by
  have ⟨a,b⟩ := (membership _ _).mp h
  have m : i ∈ s \ used l := by
    refine Finset.mem_sdiff.mpr ⟨hi,fun q => ?_⟩
    obtain ⟨c,g,w⟩ := used_iff.mp q
    exact (Finset.mem_erase.mp ((b c g).2 w)).1 rfl
  refine ⟨(member _ _).mpr ?_,m⟩
  rw [complete,List.pairwise_cons,List.forall_mem_cons]
  refine ⟨⟨fun c g => Finset.disjoint_left.mpr fun _ t u =>
      (Finset.mem_sdiff.mp t).2 (used_iff.mpr ⟨c,g,u⟩),a⟩,
    ⟨⟨⟨i,m⟩,Finset.sdiff_subset⟩,fun c g =>
      ⟨(b c g).1,Finset.Subset.trans (b c g).2 (Finset.erase_subset _ _)⟩⟩,?_⟩
  intro j v
  by_cases q : j ∈ used l
  · obtain ⟨c,g,w⟩ := used_iff.mp q
    exact ⟨c,List.mem_cons_of_mem _ g,w⟩
  exact ⟨_,List.mem_cons_self,Finset.mem_sdiff.mpr ⟨v,q⟩⟩

theorem recover {b : Finset ι} {l : List (Finset ι)} (h : b :: l ∈ partitions s) :
    complete s l = b :: l := by
  obtain ⟨a,q,v⟩ := (member _ _).mp h
  rw [List.pairwise_cons] at a
  unfold complete
  congr 1
  ext j
  rw [Finset.mem_sdiff,used_iff]
  constructor
  · rintro ⟨x,k⟩
    obtain ⟨c,w,y⟩ := v j x
    rcases List.mem_cons.mp w with rfl|w
    · exact y
    exact (k ⟨c,w,y⟩).elim
  intro x
  refine ⟨(q b List.mem_cons_self).2 x,?_⟩
  rintro ⟨c,w,y⟩
  exact Finset.disjoint_left.mp (a.1 c w) x y

theorem marked (hi : i ∈ s) :
    (partitions s).filter (starts i) = (chains (s.erase i)).image (complete s) := by
  ext l
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨h,v⟩
    cases l with
    | nil => simp [starts] at v
    | cons b l =>
      refine ⟨l,(membership _ _).mpr ?_,recover s h⟩
      obtain ⟨a,q,_⟩ := (member _ _).mp h
      rw [List.pairwise_cons] at a
      rw [List.forall_mem_cons] at q
      refine ⟨a.2,fun c w => ⟨(q.2 c w).1,fun j x => Finset.mem_erase.mpr
        ⟨?_,(q.2 c w).2 x⟩⟩⟩
      rintro rfl
      exact Finset.disjoint_left.mp (a.1 c w) v x
  rintro ⟨t,h,rfl⟩
  exact marked_head s i hi h

def index (i : ι) (l : List (Finset ι)) : ℕ := l.findIdx (fun b => decide (i ∈ b))

theorem shift_index (hi : i ∈ s) (l : List (Finset ι)) (hl : l ∈ partitions s) :
    (index i (l.rotate 1) : ℝ) + 1 = index i l + if starts i l then (l.length:ℝ) else 0 := by
  obtain ⟨a,q,k⟩ := (member s l).mp hl
  cases l with
  | nil => simpa using (k i hi)
  | cons b l =>
    rw [show (b :: l).rotate 1 = l ++ [b] by simp [List.rotate_cons_succ]]
    rw [List.pairwise_cons] at a
    by_cases h : i ∈ b
    · have y : index i l = l.length := by
        apply List.findIdx_eq_length_of_false
        intro c w
        simpa using Finset.disjoint_left.mp (a.1 c w) h
      unfold index at *
      simp [List.findIdx_cons,List.findIdx_append,starts,h,y]
    have y : index i l < l.length := by
      obtain ⟨c,w,v⟩ := k i hi
      refine List.findIdx_lt_length_of_exists ⟨c,?_,by simpa using v⟩
      rcases List.mem_cons.mp w with rfl|w
      · exact (h v).elim
      exact w
    unfold index at *
    simp [List.findIdx_cons,List.findIdx_append,starts,h,y]

theorem cut (hi : i ∈ s) (f : List (Finset ι) → ℝ)
    (hf : ∀ l ∈ partitions s, f (l.rotate 1) = f l) :
    ∑ l ∈ partitions s, f l / l.length =
      ∑ l ∈ chains (s.erase i), f (complete s l) := by
  let g (l : List (Finset ι)) := (index i l : ℝ) * (f l / l.length)
  have part (l : List (Finset ι)) (h : l ∈ partitions s) :
      f l / l.length = (if starts i l then f l else 0) + g l - g (l.rotate 1) := by
    have a : (l.length : ℝ) ≠ 0 := by
      have t := ((member s l).mp h).2.2 i hi
      have b : l ≠ [] := by rintro rfl; simp at t
      exact_mod_cast List.length_pos_iff.mpr b |>.ne'
    unfold g
    rw [hf _ h, List.length_rotate]
    have e := shift_index s i hi l h
    split_ifs at * <;> field_simp <;> linear_combination f l * e
  have e := Finset.sum_congr (s₁ := partitions s) rfl part
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,sum_rotate,add_sub_cancel_right,
    ← Finset.sum_filter,marked s i hi,Finset.sum_image] at e
  · exact e
  exact fun _ _ _ _ h => (List.cons.inj h).2

end Continuum.BlockRotation
