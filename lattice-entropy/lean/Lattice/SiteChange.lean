module

public import Lattice.Crystal

/-!
# Comparing two samples by changing single sites
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Lattice.SiteChange

variable {G : Type*} [DecidableEq G]

def cost (q : Finset G → ℝ) (A : Finset G) (x : G) : ℝ := q (insert x A) - q A

/-- A pointwise bound on the insertion cost controls a change on any
prescribed finite set. No factor depending on the ambient volume appears. -/
theorem extend {q : Finset G → ℝ} {F : Finset G} {w : G → ℝ}
    (b : ∀ x ∈ F, ∀ A : Finset G, A ⊆ F → x ∉ A → |cost q A x| ≤ w x)
    {A C : Finset G} (sub : C ⊆ A) (a : A ⊆ F) :
    |q A - q C| ≤ ∑ x ∈ A \ C, w x := by
  classical
  suffices ∀ D : Finset G, Disjoint D C → D ∪ C ⊆ F →
      |q (D ∪ C) - q C| ≤ ∑ x ∈ D, w x by
    specialize this (A \ C) sdiff_disjoint
    rw [sdiff_union_of_subset sub] at this
    exact this a
  intro D
  induction D using Finset.induction_on with
  | empty => simp
  | @insert x D hx ih =>
    intro dis incl
    rw [insert_union] at incl ⊢
    rw [sum_insert hx]
    obtain ⟨h₁,h₂⟩ := Finset.disjoint_insert_left.mp dis
    obtain ⟨hxF,hDF⟩ := insert_subset_iff.mp incl
    refine (abs_sub_le _ (q (D ∪ C)) _).trans (add_le_add ?_ (ih h₂ hDF))
    exact b x hxF _ hDF (by simp [hx,h₁])

theorem compare {q : Finset G → ℝ} {F : Finset G} {w : G → ℝ}
    (b : ∀ x ∈ F, ∀ A : Finset G, A ⊆ F → x ∉ A → |cost q A x| ≤ w x)
    {A C : Finset G} (a : A ⊆ F) (c : C ⊆ F) :
    |q A - q C| ≤ (∑ x ∈ A \ C, w x) + ∑ x ∈ C \ A, w x := by
  have i := extend b (Finset.inter_subset_left (s₂ := C)) a
  have j := extend b (Finset.inter_subset_right (s₁ := A)) c
  rw [show A \ (A ∩ C) = A \ C by ext x; simp] at i
  rw [show C \ (A ∩ C) = C \ A by ext x; simp] at j
  rw [abs_sub_comm] at j
  exact (abs_sub_le _ (q (A ∩ C)) _).trans (add_le_add i j)

def changes (A C V : Finset G) : Prop :=
  ∀ x, x ∉ V → (x ∈ A ↔ x ∈ C)

theorem bound {q : Finset G → ℝ} {F : Finset G} {w : G → ℝ}
    (b : ∀ x ∈ F, ∀ A : Finset G, A ⊆ F → x ∉ A → |cost q A x| ≤ w x)
    (w0 : ∀ x, 0 ≤ w x)
    {A C V : Finset G} (a : A ⊆ F) (c : C ⊆ F) (v : changes A C V) :
    |q A - q C| ≤ ∑ x ∈ V, w x := by
  have i : (A \ C) ∪ (C \ A) ⊆ V := by
    intro x hx
    by_contra hv
    have := v x hv
    rcases mem_union.mp hx with h|h
    · exact (mem_sdiff.mp h).2 (this.mp (mem_sdiff.mp h).1)
    · exact (mem_sdiff.mp h).2 (this.mpr (mem_sdiff.mp h).1)
  have j : Disjoint (A \ C) (C \ A) := by
    rw [Finset.disjoint_left]
    exact fun x h k => (mem_sdiff.mp h).2 (mem_sdiff.mp k).1
  apply (compare b a c).trans
  rw [← sum_union j]
  exact sum_le_sum_of_subset_of_nonneg i (fun x _ _ => w0 x)

#print axioms bound

end Lattice.SiteChange
