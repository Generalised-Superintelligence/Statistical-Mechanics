module

public import Lattice.SamplingPolyLocal

@[expose] public section

noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical Pointwise InnerProductSpace
open Lattice.Crystal

namespace Lattice.SamplingPoly

section Discrete

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Roots of two successive opposite membership transitions. -/
def alternating (A : Finset G) (k h : G) (x : G) : Prop :=
  (x ∈ A ∧ x+k ∉ A ∧ x+k+h ∈ A) ∨
  (x ∉ A ∧ x+k ∈ A ∧ x+k+h ∉ A)

def turns (A : Finset G) (k h : G) : Finset G :=
  (A ∪ A.image (fun y => y-k)).filter (alternating A k h)

theorem mem_turns (A : Finset G) (k h x : G) :
    x ∈ turns A k h ↔ alternating A k h x := by
  rw [turns, Finset.mem_filter]
  refine ⟨And.right,fun hx => ⟨?_,hx⟩⟩
  rcases hx with ⟨hx,_,_⟩|⟨_,hk,_⟩
  · exact Finset.mem_union_left _ hx
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x+k,hk,add_sub_cancel_right _ _⟩)

/-- Exact discrepancy in adding two successive displacements. -/
theorem add_crossings (A : Finset G) (k h : G) :
    crossings A k + crossings A h = crossings A (k+h) + (turns A k h).card := by
  let U := A ∪ A.image (fun y => y-k)
  let X := fun x : G => x ∈ A ∧ x+k ∉ A
  let Y := fun x : G => x+k ∈ A ∧ x+k+h ∉ A
  let Z := fun x : G => x ∈ A ∧ x+(k+h) ∉ A
  have hz : (A.filter fun x => x+(k+h) ∉ A) = U.filter Z := by
    ext x
    simp only [Z,Finset.mem_filter, U,Finset.mem_union]
    tauto
  have hx : (A.filter fun x => x+k ∉ A) = U.filter X := by
    ext x
    simp only [X,Finset.mem_filter,U,Finset.mem_union]
    tauto
  have hy : ((A.filter fun x => x+h ∉ A).image (fun y => y-k)) = U.filter Y := by
    ext x
    simp only [Finset.mem_image,Finset.mem_filter,Y,U,Finset.mem_union]
    constructor
    · rintro ⟨y,⟨hy1,hy2⟩,rfl⟩
      simp only [sub_add_cancel]
      exact ⟨Or.inr ⟨y,hy1,rfl⟩,hy1,hy2⟩
    · rintro ⟨_,hy1,hy2⟩
      exact ⟨x+k,⟨hy1,hy2⟩,add_sub_cancel_right _ _⟩
  have hcard := Finset.card_image_of_injective (A.filter fun x => x+h ∉ A)
    (show Function.Injective (fun y : G => y-k) from fun x y e => sub_left_injective e)
  rw [hy] at hcard
  unfold crossings
  rw [hx,hz,← hcard]
  change (U.filter X).card+(U.filter Y).card =
    (U.filter Z).card+(U.filter (alternating A k h)).card
  simp only [Finset.card_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [X,Y,Z,alternating,add_assoc]
  by_cases hx : x ∈ A <;> by_cases hk : x+k ∈ A <;> by_cases hh : x+(k+h) ∈ A <;>
    simp [hx,hk,hh]

/-- Additivity defects of long displacements add up from alternating
triples. -/
theorem long_crossings (A : Finset G) (h : G) (m : ℕ) :
    m * crossings A h = crossings A (m • h) +
      ∑ k ∈ Finset.range m, (turns A (k • h) h).card := by
  induction m with
  | zero =>
    simp only [zero_mul,zero_nsmul,Finset.range_zero,Finset.sum_empty,add_zero,crossings]
    rw [show (A.filter fun x => x∉A) = ∅ by ext x; simp]
    rfl
  | succ m ih =>
    rw [Nat.succ_mul, ih, Finset.sum_range_succ, succ_nsmul]
    have eq := add_crossings A (m • h) h
    omega

end Discrete

end Lattice.SamplingPoly
