module

public import Thermal.BlockCode

/-!
# A simultaneous allocation of finite-volume entropy

A greedy allocation reaches the total entropy and stays below the
entropy of every subregion. Applying the same upper bound on the
complement gives the lower bound by conditional entropy. The site
allocation need not be periodic or translation invariant.
-/

@[expose] public section
noncomputable section
open Finset Thermal.Observation
namespace Thermal.Allocation

variable {I : Type*} [DecidableEq I]

theorem greedy {f : Finset I → ℝ} (empty : f ∅ = 0)
    (sub : ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B) (Q : Finset I) :
    ∃ a : I → ℝ, ∑ i ∈ Q, a i = f Q ∧ ∀ D ⊆ Q, ∑ i ∈ D, a i ≤ f D := by
  induction Q using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,by simp [empty],fun D h => ?_⟩
    simp [subset_empty.mp h,empty]
  | @insert i Q hi ih =>
    obtain ⟨a,q,g⟩ := ih
    let b := fun j => if j = i then f (insert i Q) - f Q else a j
    have e (A : Finset I) (h : A ⊆ Q) :
        ∑ j ∈ A, b j = ∑ j ∈ A, a j := by
      exact sum_congr rfl fun j hj => by simp [b,show j ≠ i by rintro rfl; exact hi (h hj)]
    refine ⟨b,?_,fun D h => ?_⟩
    · rw [sum_insert hi,e Q (Subset.refl _),q]
      simp [b]
    by_cases d : i ∈ D
    · have t : D.erase i ⊆ Q := by
        intro j hj
        exact (mem_insert.mp (h (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
      have u : D ∪ Q = insert i Q := by
        exact Subset.antisymm (union_subset h (subset_insert ..))
          (insert_subset (mem_union_left _ d) subset_union_right)
      have w : D ∩ Q = D.erase i := by
        ext j
        rw [mem_inter,mem_erase]
        exact ⟨fun k => ⟨by rintro rfl; exact hi k.2,k.1⟩,fun k =>
          ⟨k.2,t (mem_erase.mpr k)⟩⟩
      have r := sub D Q
      rw [u,w] at r
      rw [← add_sum_erase D b d,e _ t,show b i = f (insert i Q) - f Q by simp [b]]
      linarith only [r,g _ t]
    · have t : D ⊆ Q :=
        fun j hj => (mem_insert.mp (h hj)).resolve_left (by rintro rfl; exact d hj)
      rw [e D t]
      exact g D t

variable {Ω α : Type*} [Fintype Ω] [DecidableEq α]
variable (X : I → Ω → α) {p : Ω → ℝ} (pos : ∀ x, 0 < p x) (norm : ∑ x, p x = 1)

include pos norm in
theorem entropy (Q : Finset I) :
    ∃ a : I → ℝ, ∑ i ∈ Q, a i = info X p Q ∧
      ∀ D ⊆ Q, info X p Q - info X p (Q \ D) ≤ ∑ i ∈ D, a i ∧
        ∑ i ∈ D, a i ≤ info X p D := by
  obtain ⟨a,q,g⟩ := greedy (Observation.empty X norm) (fun A B => BlockCode.submodular X pos norm A B) Q
  refine ⟨a,q,fun D h => ⟨?_,g D h⟩⟩
  have u := sum_sdiff (f := a) h
  linarith only [u,q,g (Q \ D) sdiff_subset]

include pos norm in
theorem pressure (Q : Finset I) (e : I → ℝ) (L err : Finset I → ℝ)
    (upper : ∀ D ⊆ Q, info X p D + ∑ i ∈ D, e i ≤ L D + err D)
    (lower : ∀ D ⊆ Q, L D - err D ≤ info X p Q - info X p (Q \ D) + ∑ i ∈ D, e i) :
    ∃ a : I → ℝ, ∑ i ∈ Q, a i = info X p Q + ∑ i ∈ Q, e i ∧
      ∀ D ⊆ Q, |L D - ∑ i ∈ D, a i| ≤ err D := by
  obtain ⟨b,r,v⟩ := entropy X pos norm Q
  refine ⟨fun i => b i + e i,by rw [sum_add_distrib,r],fun D h => ?_⟩
  rw [sum_add_distrib]
  obtain ⟨u,w⟩ := v D h
  exact abs_le.mpr ⟨by linarith only [w,upper D h],by linarith only [u,lower D h]⟩

end Thermal.Allocation
