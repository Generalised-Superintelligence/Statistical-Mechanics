module

public import Continuum.BlockRotation

/-!
# Cutting a permutation into blocks

A linear ordering of a finite set is a list without repetitions that
exhausts the set. Cutting at the prescribed positive sizes gives an
ordered partition, and every ordering inside each block is allowed.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
open Continuum.MarkedPartitions Continuum.BlockRotation
namespace Continuum.BlockOrders

variable {ι : Type*} [DecidableEq ι]

def orders (s : Finset ι) := s.toList.permutations.toFinset
def sizes (l : List (Finset ι)) := l.map Finset.card
def ways (m : List ℕ) := (m.map Nat.factorial).prod
def compositions (s : Finset ι) := (partitions s).image sizes

def cutAt : List ℕ → List ι → List (Finset ι)
  | [], _ => []
  | n :: m, w => (w.take n).toFinset :: cutAt m (w.drop n)

def words : List (Finset ι) → Finset (List ι)
  | [] => {[]}
  | b :: l => ((orders b) ×ˢ (words l)).image fun p => p.1 ++ p.2

theorem order_iff {w : List ι} {s : Finset ι} :
    w ∈ orders s ↔ w.Nodup ∧ w.toFinset = s := by
  rw [orders,List.mem_toFinset,List.mem_permutations]
  constructor
  · intro h
    exact ⟨s.nodup_toList.perm h.symm,by ext; simp [h.mem_iff]⟩
  rintro ⟨q,rfl⟩
  exact (List.perm_ext_iff_of_nodup q (Finset.nodup_toList _)).mpr (by simp)

theorem length {w : List ι} {s : Finset ι} (h : w ∈ orders s) : w.length = s.card := by
  obtain ⟨q,rfl⟩ := order_iff.mp h
  exact (List.toFinset_card_of_nodup q).symm

theorem count (s : Finset ι) : (orders s).card = s.card.factorial := by
  rw [orders,List.toFinset_card_of_nodup (List.nodup_permutations _ s.nodup_toList),
    List.length_permutations,Finset.length_toList]

theorem cut_split {w : List ι} (h : w.Nodup) (n : ℕ) :
    (w.take n).Nodup ∧ (w.drop n).Nodup ∧
    Disjoint (w.take n).toFinset (w.drop n).toFinset := by
  have v := List.nodup_append.mp (show (w.take n ++ w.drop n).Nodup by simpa using h)
  exact ⟨v.1,v.2.1,Finset.disjoint_left.mpr fun _ a b => v.2.2 _
    (List.mem_toFinset.mp a) _ (List.mem_toFinset.mp b) rfl⟩

theorem joined {w : List ι} {l : List (Finset ι)} (h : w ∈ words l)
    (e : l.Pairwise Disjoint) : w ∈ orders (used l) ∧ cutAt (sizes l) w = l := by
  induction l generalizing w with
  | nil =>
    simp only [words,Finset.mem_singleton] at h
    simp [h,order_iff,used,sizes,cutAt]
  | cons b l ih =>
    rw [words,Finset.mem_image] at h
    obtain ⟨⟨t,v⟩,a,rfl⟩ := h
    obtain ⟨c,d⟩ := Finset.mem_product.mp a
    rw [List.pairwise_cons] at e
    obtain ⟨r,f⟩ := ih d e.2
    obtain ⟨q,g⟩ := order_iff.mp c
    obtain ⟨k,j⟩ := order_iff.mp r
    constructor
    · rw [order_iff,List.nodup_append,List.toFinset_append,g,j]
      refine ⟨⟨q,k,?_⟩,by ext; simp [used_iff]⟩
      rintro x hx y hy rfl
      have w : x ∈ used l := j ▸ List.mem_toFinset.mpr hy
      obtain ⟨z,hz,xz⟩ := used_iff.mp w
      exact Finset.disjoint_left.mp (e.1 z hz) (g ▸ List.mem_toFinset.mpr hx) xz
    change cutAt (b.card :: sizes l) (t ++ v) = _
    rw [cutAt,← length c,List.take_left,List.drop_left,g,f]

theorem multiplicity (l : List (Finset ι)) :
    (words l).card = ways (sizes l) := by
  induction l with
  | nil => simp [words,ways,sizes]
  | cons b l ih =>
    rw [words,Finset.card_image_iff.mpr,Finset.card_product,count,ih]
    · simp [ways,sizes]
    rintro ⟨x,y⟩ a ⟨u,v⟩ e h
    have k : x ++ y = u ++ v := h
    have f := length (Finset.mem_product.mp a).1
    have g := length (Finset.mem_product.mp e).1
    change x.length = b.card at f
    change u.length = b.card at g
    have t := congrArg (List.take b.card) k
    have d := congrArg (List.drop b.card) k
    rw [← f,List.take_left,f,← g,List.take_left] at t
    rw [← f,List.drop_left,f,← g,List.drop_left] at d
    exact Prod.ext t d

theorem cut_valid {m : List ℕ} {w : List ι} (h : w.Nodup)
    (p : ∀ n ∈ m, 0 < n) (q : m.sum = w.length) :
    cutAt m w ∈ partitions w.toFinset ∧ sizes (cutAt m w) = m ∧
      w ∈ words (cutAt m w) := by
  induction m generalizing w with
  | nil =>
    have k : w = [] := List.length_eq_zero_iff.mp q.symm
    simp [k,cutAt,member,sizes,words]
  | cons n m ih =>
    rw [List.forall_mem_cons] at p
    rw [List.sum_cons] at q
    obtain ⟨a,b,d⟩ := cut_split h n
    have z : n ≤ w.length := by omega
    have e : (w.take n).toFinset.card = n := by
      rw [List.toFinset_card_of_nodup a,List.length_take,min_eq_left z]
    obtain ⟨k,r,v⟩ := ih b p.2 (by rw [List.length_drop]; omega)
    rw [cutAt]
    refine ⟨?_,?_,?_⟩
    · obtain ⟨g,j,t⟩ := (member _ _).mp k
      have eq : w.toFinset = (w.take n).toFinset ∪ (w.drop n).toFinset := by
        rw [← List.toFinset_append,List.take_append_drop]
      rw [member,List.pairwise_cons,List.forall_mem_cons,eq]
      refine ⟨⟨fun c l => Disjoint.mono_right (j c l).2 d,g⟩,
        ⟨⟨Finset.card_pos.mp (e.symm ▸ p.1),Finset.subset_union_left⟩,
          fun c l => ⟨(j c l).1,Finset.Subset.trans (j c l).2 Finset.subset_union_right⟩⟩,?_⟩
      intro i x
      rcases Finset.mem_union.mp x with y|y
      · exact ⟨_,List.mem_cons_self,y⟩
      obtain ⟨c,f,y⟩ := t i y
      exact ⟨c,List.mem_cons_of_mem _ f,y⟩
    · exact congrArg₂ List.cons e r
    rw [words]
    exact Finset.mem_image.mpr ⟨(w.take n,w.drop n),Finset.mem_product.mpr
      ⟨order_iff.mpr ⟨a,rfl⟩,v⟩,List.take_append_drop n w⟩

theorem size_sum {s : Finset ι} {l : List (Finset ι)} (h : l ∈ partitions s) :
    (sizes l).sum = s.card := by
  have a := ((member s l).mp h).1
  have w := (Finset.mem_filter.mp h).2
  rw [← w]
  clear w h
  induction l with
  | nil => simp [used,sizes]
  | cons b l ih =>
    rw [List.pairwise_cons] at a
    have e : used (b :: l) = b ∪ used l := by ext; simp [used_iff]
    have k : Disjoint b (used l) := by
      refine Finset.disjoint_left.mpr fun j h q => ?_
      obtain ⟨c,g,v⟩ := used_iff.mp q
      exact Finset.disjoint_left.mp (a.1 c g) h v
    change (b.card :: sizes l).sum = _
    rw [List.sum_cons,ih a.2,e,Finset.card_union_of_disjoint k]

theorem comp_iff {s : Finset ι} {m : List ℕ} :
    m ∈ compositions s ↔ (∀ n ∈ m, 0 < n) ∧ m.sum = s.card := by
  rw [compositions, Finset.mem_image]
  constructor
  · rintro ⟨l,h,rfl⟩
    refine ⟨?_,size_sum h⟩
    intro n a
    obtain ⟨b,g,rfl⟩ := List.mem_map.mp a
    exact Finset.card_pos.mpr (((member _ _).mp h).2.1 _ g).1
  rintro ⟨p,q⟩
  obtain ⟨k,e,_⟩ := cut_valid s.nodup_toList p (q.trans s.length_toList.symm)
  rw [Finset.toList_toFinset] at k
  exact ⟨_,k,e⟩

theorem fiber {s : Finset ι} {l : List (Finset ι)} (h : l ∈ partitions s) :
    (orders s).filter (fun w => cutAt (sizes l) w = l) = words l := by
  ext w
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨a,e⟩
    have d := comp_iff.mp (show sizes l ∈ compositions s from Finset.mem_image_of_mem _ h)
    have t := (cut_valid (order_iff.mp a).1 d.1 (d.2.trans (length a).symm)).2.2
    rwa [e] at t
  intro v
  have q := joined v ((member _ _).mp h).1
  rwa [(Finset.mem_filter.mp h).2] at q

theorem ways_pos (m : List ℕ) : 0 < ways m := by
  induction m with
  | nil => simp [ways]
  | cons n m h =>
    exact Nat.mul_pos (Nat.factorial_pos _) h

end Continuum.BlockOrders
