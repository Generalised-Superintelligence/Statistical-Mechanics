module

public import Lattice.PatternContrastCore
public import Lattice.PatternLossHit

/-!
# Integrated contrast estimates

The L¹ change of the pooled contrast is controlled by the size of the
crossing set of the pool times the L¹ distance of the two occupations.
A second translation difference is therefore controlled by the product
of the two crossing counts.
-/

@[expose] public section
noncomputable section
open Set
open scoped Classical BigOperators
open Lattice.Crystal Lattice.Pattern
namespace Lattice.PatternContrast

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem summable_shift_difference (A A' : Finset G) (e : G) :
    Summable (fun m => |hit A (m+e)-hit A' (m+e)|) :=
  ((PatternLoss.summable_hit_shift A e).sub (PatternLoss.summable_hit_shift A' e)).abs

theorem summable_pool_difference (V A A' : Finset G) :
    Summable (fun m => ∑ e ∈ V, |hit A (m+e)-hit A' (m+e)|) := by
  induction V using Finset.induction_on with
  | empty => simp
  | insert e V he ih =>
    simp only [Finset.sum_insert he]
    exact (summable_shift_difference A A' e).add ih

theorem sum_pool_difference (V A A' : Finset G) :
    (∑' m, ∑ e ∈ V, |hit A (m+e)-hit A' (m+e)|) = (V.card:ℝ)*distance A A' := by
  rw [Summable.tsum_finsetSum (fun i _ => summable_shift_difference A A' i)]
  have he (i : G) : (∑' m, |hit A (m+i)-hit A' (m+i)|) = distance A A' :=
    (Equiv.addRight i).tsum_eq (fun m => |hit A m-hit A' m|)
  simp_rw [he,Finset.sum_const,nsmul_eq_mul]

theorem difference_summable (W A A' : Finset G) (y : G) :
    Summable (fun m => |(contrast W A y m:ℝ) - contrast W A' y m|) :=
  ((summable_pool_difference (shifted W y \ W) A A').add
    (summable_pool_difference (W \ shifted W y) A A')).of_nonneg_of_le
      (fun _ => abs_nonneg _) (contrast_difference_pointwise W A A' y)

theorem difference_bound (W A A' : Finset G) (y : G) :
    (∑' m, |(contrast W A y m:ℝ) - contrast W A' y m|) ≤
      2*(crossings W y:ℝ)*distance A A' := by
  have h₁ := summable_pool_difference (shifted W y \ W) A A'
  have h₂ := summable_pool_difference (W \ shifted W y) A A'
  calc
    _ ≤ (∑' m, ((∑ e ∈ shifted W y \ W, |hit A (m+e)-hit A' (m+e)|) +
      (∑ e ∈ W \ shifted W y, |hit A (m+e)-hit A' (m+e)|))) :=
      (difference_summable W A A' y).tsum_le_tsum (contrast_difference_pointwise W A A' y) (h₁.add h₂)
    _ = _ := by
      rw [Summable.tsum_add h₁ h₂,sum_pool_difference,sum_pool_difference,
        shifted_diff_card,diff_shifted_card]
      ring

theorem contrast_empty (W : Finset G) (y m : G) :
    (contrast W ∅ y m : ℝ) = 0 := by simp [contrast_eq,hit]

theorem contrast_summable (W A : Finset G) (y : G) :
    Summable (fun m => |(contrast W A y m : ℝ)|) := by
  simpa only [contrast_empty,sub_zero] using difference_summable W A ∅ y

theorem contrast_shift (W A : Finset G) (y z m : G) :
    (contrast W (A.image fun x => x-y) z m:ℝ) = contrast W A z (m+y) := by
  simp only [contrast_eq,PatternLoss.hit_image_sub,add_right_comm]

theorem second_difference_eq (W A : Finset G) (y m : G) :
    |(contrast W A (y+y) m:ℝ) - 2*contrast W A y m| =
      |(contrast W A y m:ℝ) - contrast W (A.image fun x => x-y) y m| := by
  rw [contrast_shift,abs_sub_comm]
  congr 1
  simp only [contrast,Int.cast_sub,add_assoc]
  ring

theorem second_difference_summable (W A : Finset G) (y : G) :
    Summable (fun m => |(contrast W A (y+y) m:ℝ) - 2*contrast W A y m|) := by
  simp_rw [second_difference_eq]
  exact difference_summable W A _ y

theorem second_difference_bound (W A : Finset G) (y : G) :
    (∑' m, |(contrast W A (y+y) m:ℝ) - 2*contrast W A y m|) ≤
      4*(crossings W y:ℝ)*(crossings A y:ℝ) := by
  simp_rw [second_difference_eq]
  have h := difference_bound W A (A.image fun x => x-y) y
  rw [PatternLoss.distance_shift] at h
  exact h.trans_eq (by ring)

#print axioms difference_bound
#print axioms second_difference_bound
#print axioms second_difference_summable

end Lattice.PatternContrast
