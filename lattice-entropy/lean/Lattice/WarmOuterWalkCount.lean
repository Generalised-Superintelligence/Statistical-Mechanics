module

public import Lattice.WarmGainCountBase

/-! Counts of walks meeting a deleted finite region. -/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Classical
namespace Lattice.WarmOuterWalk

variable {G ι : Type*} [AddCommGroup G]

def affected (E : Finset G) (z : ι → G) (l : List (Finset ι)) : Finset G :=
  (ColdLoss.offsets z l).biUnion fun v => E.image (fun e => e-v)

theorem mem_affected {E : Finset G} {z : ι → G} {l : List (Finset ι)} {x : G} :
    x ∈ affected E z l ↔ ∃ v ∈ ColdLoss.offsets z l, x+v ∈ E := by
  simp only [affected,Finset.mem_biUnion,Finset.mem_image]
  constructor
  · rintro ⟨v,hv,e,he,rfl⟩
    exact ⟨v,hv,by simpa only [sub_add_cancel] using he⟩
  · rintro ⟨v,hv,hx⟩
    exact ⟨v,hv,x+v,hx,add_sub_cancel_right x v⟩

theorem zero_mem_offsets (z : ι → G) (l : List (Finset ι)) : 0 ∈ ColdLoss.offsets z l :=
  List.mem_toFinset.mpr (ColdLoss.origin_mem z l 0)

theorem affected_union (E : Finset G) (z : ι → G) (l : List (Finset ι)) :
    affected E z l = E ∪ WarmGainCount.gained E z l := by
  ext x
  rw [mem_affected,Finset.mem_union,WarmGainCount.mem_gained]
  by_cases hx : x ∈ E
  · simp only [hx,true_or,iff_true]
    exact ⟨0,zero_mem_offsets z l,by simpa only [add_zero] using hx⟩
  · simp [hx]

theorem affected_card (E : Finset G) (z : ι → G) (l : List (Finset ι)) :
    (affected E z l).card = E.card + (WarmGainCount.gained E z l).card := by
  rw [affected_union,Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun x hx hy => (WarmGainCount.mem_gained.mp hy).1 hx

theorem affected_card_le (E : Finset G) (z : ι → G) (l : List (Finset ι)) :
    (affected E z l).card ≤ (l.length+1)*E.card := by
  calc
    _ ≤ ∑ v ∈ ColdLoss.offsets z l, (E.image (fun e => e-v)).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ ColdLoss.offsets z l, E.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = (ColdLoss.offsets z l).card * E.card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (ColdLoss.offsets_card z l)

theorem retained_sdiff_subset (E U : Finset G) (z : ι → G) (l : List (Finset ι)) :
    ColdLoss.retained (U\E) z l ⊆ ColdLoss.retained U z l := by
  intro x hx
  simp only [ColdLoss.retained,Finset.mem_filter,Finset.mem_sdiff] at hx ⊢
  exact ⟨hx.1.1,fun v hv => (hx.2 v hv).1⟩

theorem removed_eq (E U : Finset G) (z : ι → G) (l : List (Finset ι)) :
    ColdLoss.retained U z l \ ColdLoss.retained (U\E) z l = ColdLoss.retained U z l ∩ affected E z l := by
  ext x
  simp only [Finset.mem_sdiff,Finset.mem_inter,mem_affected,ColdLoss.retained,Finset.mem_filter]
  constructor
  · rintro ⟨⟨hx,hpath⟩,hn⟩
    refine ⟨⟨hx,hpath⟩,?_⟩
    by_contra h
    push Not at h
    exact hn ⟨⟨hx,by simpa only [add_zero] using h 0 (zero_mem_offsets z l)⟩,
      fun v hv => ⟨hpath v hv,h v hv⟩⟩
  · rintro ⟨⟨hx,hpath⟩,v,hv,hE⟩
    exact ⟨⟨hx,hpath⟩,fun hn => (hn.2 v hv).2 hE⟩

def removedCount (E U : Finset G) (z : ι → G) (l : List (Finset ι)) : ℝ :=
  ((ColdLoss.retained U z l \ ColdLoss.retained (U\E) z l).card:ℝ)

theorem removedCount_eq (E U : Finset G) (z : ι → G) (l : List (Finset ι)) :
    removedCount E U z l = (ColdLoss.retained U z l).card-(ColdLoss.retained (U\E) z l).card := by
  rw [removedCount,Finset.card_sdiff_of_subset (retained_sdiff_subset E U z l),Nat.cast_sub (Finset.card_le_card (retained_sdiff_subset E U z l))]

theorem removedCount_bound (E U : Finset G) (z : ι → G) (l : List (Finset ι)) :
    |removedCount E U z l| ≤ (l.length+1)*(E.card:ℝ) := by
  have h : 0 ≤ removedCount E U z l := by unfold removedCount; positivity
  rw [abs_of_nonneg h,removedCount,removed_eq]
  exact_mod_cast (Finset.card_le_card (Finset.inter_subset_right : ColdLoss.retained U z l ∩ affected E z l ⊆ affected E z l)).trans (affected_card_le E z l)

theorem removedCount_eventually (E : Finset G) (U : ℕ → Finset G)
    (hU : ∀ x, ∀ᶠ j in atTop, x ∈ U j) (z : ι → G) (l : List (Finset ι)) :
    ∀ᶠ j in atTop, removedCount E (U j) z l = (E.card:ℝ) + WarmGainCount.gainCount E z l := by
  let W := (affected E z l).biUnion (fun i => (ColdLoss.offsets z l).image (fun v => i+v))
  have hW : ∀ᶠ j in atTop, ∀ x ∈ W, x ∈ U j := by
    exact (eventually_all_finset W).mpr (fun x _ => hU x)
  filter_upwards [hW] with j hj
  have hsub : affected E z l ⊆ ColdLoss.retained (U j) z l := by
    intro x hx
    have path (v : G) (hv : v ∈ ColdLoss.offsets z l) : x+v ∈ U j := by
      apply hj
      exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr ⟨v,hv,rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨by simpa only [add_zero] using path 0 (zero_mem_offsets z l),path⟩
  rw [removedCount,removed_eq,Finset.inter_eq_right.mpr hsub,affected_card,Nat.cast_add,WarmGainCount.gainCount]

#print axioms removedCount_eventually

end Lattice.WarmOuterWalk
