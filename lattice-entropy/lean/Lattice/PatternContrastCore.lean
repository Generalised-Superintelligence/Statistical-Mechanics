module

public import Lattice.Pattern

/-!
# A convolution identity for the pooled contrast

A translation difference can be moved from the occupation mask to the
pooling mask. The common part of the two pooling sets cancels exactly.
-/

@[expose] public section
noncomputable section
open Set
open scoped Classical BigOperators
open Lattice.Crystal
namespace Lattice.PatternContrast

open Lattice.Pattern

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def shifted (W : Finset G) (y : G) := W.image fun e => e+y

theorem shifted_card (W : Finset G) (y : G) : (shifted W y).card = W.card :=
  Finset.card_image_of_injective W (fun _ _ h => add_right_cancel h)

theorem shifted_diff_card (W : Finset G) (y : G) :
    (shifted W y \ W).card = crossings W y := by
  have e : shifted W y \ W = (W.filter fun i => i+y ∉ W).image (fun e => e+y) := by
    ext x
    simp only [shifted,Finset.mem_sdiff,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,hx⟩
      exact ⟨i,⟨hi,hx⟩,rfl⟩
    · rintro ⟨i,⟨hi,hx⟩,rfl⟩
      exact ⟨⟨i,hi,rfl⟩,hx⟩
  rw [e,Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h),crossings]

theorem diff_shifted_card (W : Finset G) (y : G) :
    (W \ shifted W y).card = crossings W y := by
  rw [Finset.card_sdiff_comm (shifted_card W y).symm,shifted_diff_card]

theorem pool_eq (W A : Finset G) (m : G) :
    (pool W A m : ℝ) = ∑ e ∈ W, hit A (m+e) := by
  rw [pool,Int.cast_natCast]
  simp [hit]

theorem contrast_eq (W A : Finset G) (y m : G) :
    (contrast W A y m : ℝ) =
      (∑ e ∈ shifted W y, hit A (m+e)) - (∑ e ∈ W, hit A (m+e)) := by
  rw [contrast,Int.cast_sub,pool_eq,pool_eq,shifted,Finset.sum_image]
  · congr 1
    exact Finset.sum_congr rfl fun e _ => by rw [add_assoc,add_comm y e]
  · exact fun _ _ _ _ h => add_right_cancel h

omit [AddCommGroup G] in
theorem sum_diff_cancel (W V : Finset G) (q : G → ℝ) :
    (∑ e ∈ V, q e) - (∑ e ∈ W, q e) =
      (∑ e ∈ V \ W, q e) - (∑ e ∈ W \ V, q e) := by
  have h₁ : V \ W = V \ (V ∩ W) := by ext e; simp
  have h₂ : W \ V = W \ (V ∩ W) := by ext e; simp
  rw [h₁,h₂,Finset.sum_sdiff_eq_sub Finset.inter_subset_left,
    Finset.sum_sdiff_eq_sub Finset.inter_subset_right]
  ring

theorem contrast_difference_eq (W A A' : Finset G) (y m : G) :
    (contrast W A y m : ℝ) - (contrast W A' y m : ℝ) =
      (∑ e ∈ shifted W y \ W, (hit A (m+e)-hit A' (m+e))) -
        (∑ e ∈ W \ shifted W y, (hit A (m+e)-hit A' (m+e))) := by
  simp only [contrast_eq]
  rw [← sum_diff_cancel W (shifted W y)]
  simp only [Finset.sum_sub_distrib]
  ring

theorem contrast_difference_pointwise (W A A' : Finset G) (y m : G) :
    |(contrast W A y m : ℝ) - (contrast W A' y m : ℝ)| ≤
      (∑ e ∈ shifted W y \ W, |hit A (m+e)-hit A' (m+e)|) +
        (∑ e ∈ W \ shifted W y, |hit A (m+e)-hit A' (m+e)|) := by
  rw [contrast_difference_eq]
  refine (abs_sub ..).trans (add_le_add ?_ ?_)
  · simpa only [Real.norm_eq_abs] using norm_sum_le (shifted W y \ W)
      (fun e => hit A (m+e)-hit A' (m+e))
  · simpa only [Real.norm_eq_abs] using norm_sum_le (W \ shifted W y)
      (fun e => hit A (m+e)-hit A' (m+e))

#print axioms contrast_difference_pointwise

end Lattice.PatternContrast
