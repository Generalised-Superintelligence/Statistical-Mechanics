module

public import Thermal.Observation

/-!
# Joining descriptions on overlapping sets

Multiply the probabilities of the two observed patterns, dividing
out the probability of their common part. The resulting weights sum
to at most one over the observed joint patterns. Some pairs agreeing
on the overlap may have no realization in the sample space.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Observation
open scoped Classical
namespace Thermal.JoinedCode

variable {Ω I α : Type*} [Fintype Ω] [DecidableEq I] [DecidableEq α]
variable (X : I → Ω → α) {p : Ω → ℝ} (pos : ∀ x, 0 < p x)
variable (A B : Finset I)

include pos

theorem local_mass (y z : Ω) :
    ∑ x ∈ cell X A z, (if x ∈ cell X B y then p x / mass X p (A ∪ B) x else 0)
      ≤ if z ∈ cell X (A ∩ B) y then 1 else 0 := by
  classical
  rw [← sum_filter]
  let T := (cell X A z).filter fun x => x ∈ cell X B y
  by_cases h : T.Nonempty
  · obtain ⟨u,hu⟩ := h
    obtain ⟨a,b⟩ := mem_filter.mp hu
    have t : z ∈ cell X (A ∩ B) y := Observation.mem.mpr fun i hi => by
      obtain ⟨c,d⟩ := mem_inter.mp hi
      exact (Observation.mem.mp a i c).symm.trans (Observation.mem.mp b i d)
    have e : T = cell X (A ∪ B) u := by
      ext x
      rw [Observation.union]
      exact ⟨fun w => ⟨Observation.trans (mem_filter.mp w).1 (swap a),
        Observation.trans (mem_filter.mp w).2 (swap b)⟩,
        fun w => mem_filter.mpr ⟨Observation.trans w.1 a,Observation.trans w.2 b⟩⟩
    simp only [t,ite_true]
    change ∑ x ∈ T, p x / mass X p (A ∪ B) x ≤ 1
    rw [e,restricted X pos]
  · rw [show (cell X A z).filter (fun x => x ∈ cell X B y) = ∅ from
      not_nonempty_iff_eq_empty.mp h,sum_empty]
    split <;> norm_num

theorem compatible (y : Ω) :
    ∑ x ∈ cell X B y, mass X p A x * (p x / mass X p (A ∪ B) x)
      ≤ mass X p (A ∩ B) y := by
  classical
  let f := fun x => if x ∈ cell X B y then p x / mass X p (A ∪ B) x else 0
  have e : ∑ x, mass X p A x * f x =
      ∑ x ∈ cell X B y, mass X p A x * (p x / mass X p (A ∪ B) x) := by
    simp only [f,mul_ite,mul_zero,← sum_filter]
    simp
  rw [← e,reduction]
  have h := sum_le_sum (s := univ) fun z _ =>
    mul_le_mul_of_nonneg_left (local_mass X pos A B y z) (pos z).le
  apply h.trans
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  simp [mass]

theorem normalized (normal : ∑ x, p x = 1) :
    ∑ x, p x * (mass X p A x * mass X p B x /
      (mass X p (A ∩ B) x * mass X p (A ∪ B) x)) ≤ 1 := by
  let f := fun x => mass X p A x * (p x / mass X p (A ∪ B) x) / mass X p (A ∩ B) x
  have e : ∑ x, p x * (mass X p A x * mass X p B x /
        (mass X p (A ∩ B) x * mass X p (A ∪ B) x)) =
      ∑ x, mass X p B x * f x := by
    exact sum_congr rfl fun x _ => by unfold f; rw [div_mul_eq_div_div]; ring
  rw [e,reduction]
  refine le_trans (b := ∑ x, p x) (sum_le_sum fun y _ => mul_le_of_le_one_right (pos y).le ?_) normal.le
  calc
    _ = ∑ x ∈ cell X B y, mass X p A x * (p x / mass X p (A ∪ B) x) /
        mass X p (A ∩ B) y := sum_congr rfl fun x hx => by
          unfold f; rw [same p (less (show A ∩ B ⊆ B from inter_subset_right) hx)]
    _ ≤ 1 := by
      rw [← sum_div,div_le_iff₀ (positive X pos _ _),one_mul]
      exact compatible X pos A B y

end Thermal.JoinedCode
