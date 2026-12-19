module
public import Lattice.Pattern
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical BigOperators
open Lattice.Pattern Lattice.Crystal
namespace Lattice.PatternLoss

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

omit [AddCommGroup G] in
theorem summable_hit (A : Finset G) : Summable (hit A) := by
  apply summable_of_ne_finset_zero (s := A)
  intro m hm
  simp [hit,hm]

omit [AddCommGroup G] in
theorem hit_sum (A : Finset G) : (∑' m, hit A m) = (A.card : ℝ) := by
  rw [tsum_eq_sum (s := A)]
  · simp [hit]
  · intro m hm
    simp [hit,hm]

theorem summable_hit_shift (A : Finset G) (y : G) :
    Summable (fun m => hit A (m+y)) :=
  (Equiv.addRight y).summable_iff.mpr (summable_hit A)

theorem hit_shift_sum (A : Finset G) (y : G) :
    (∑' m, hit A (m+y)) = (A.card : ℝ) :=
  ((Equiv.addRight y).tsum_eq (hit A)).trans (hit_sum A)

theorem summable_hit_difference (A : Finset G) (y : G) :
    Summable (fun m => |hit A (m+y)-hit A m|) :=
  ((summable_hit_shift A y).sub (summable_hit A)).abs

theorem hit_difference_identity (A : Finset G) (y m : G) :
    |hit A (m+y)-hit A m| = 2 * hit (A.filter fun x => x+y ∉ A) m +
      (hit A (m+y)-hit A m) := by
  by_cases h : m ∈ A <;> by_cases h' : m+y ∈ A <;>
    norm_num [hit,h,h',Finset.mem_filter]

theorem hit_difference_sum (A : Finset G) (y : G) :
    (∑' m, |hit A (m+y)-hit A m|) = 2*(crossings A y : ℝ) := by
  simp_rw [hit_difference_identity]
  rw [Summable.tsum_add ((summable_hit _).mul_left 2)
      ((summable_hit_shift A y).sub (summable_hit A)),
    Summable.tsum_sub (summable_hit_shift A y) (summable_hit A),
    hit_shift_sum, hit_sum, sub_self, add_zero, tsum_mul_left, hit_sum]
  rfl

theorem hit_image_sub (A : Finset G) (y m : G) :
    hit (A.image fun x => x-y) m = hit A (m+y) := by
  have h : m ∈ A.image (fun x => x-y) ↔ m+y ∈ A := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa using hx
    · intro hx
      exact ⟨m+y,hx,by simp⟩
  simp [hit,h]

theorem distance_shift (A : Finset G) (y : G) :
    distance A (A.image fun x => x-y) = 2*(crossings A y : ℝ) := by
  unfold distance
  simp_rw [hit_image_sub]
  calc
    _ = ∑' m, |hit A (m+y)-hit A m| := tsum_congr fun m => abs_sub_comm _ _
    _ = _ := hit_difference_sum A y

end Lattice.PatternLoss
