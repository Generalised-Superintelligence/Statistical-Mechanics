module
public import Lattice.PatternLossHit
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical BigOperators
open Lattice.Pattern Lattice.Crystal
namespace Lattice.PatternLoss

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem pool_real (W A : Finset G) (m : G) :
    (pool W A m : ℝ) = ∑ e ∈ W, hit A (m+e) := by
  unfold pool
  push_cast
  symm
  exact Finset.sum_boole (fun e => m+e ∈ A) W

theorem contrast_real (W A : Finset G) (y m : G) :
    (contrast W A y m : ℝ) = ∑ e ∈ W, (hit A (m+e+y)-hit A (m+e)) := by
  unfold contrast
  push_cast
  rw [pool_real,pool_real, ← Finset.sum_sub_distrib]
  congr 1
  ext e
  rw [add_right_comm m y e]

theorem summable_pool (W A : Finset G) :
    Summable (fun m => (pool W A m : ℝ)) := by
  simp_rw [pool_real]
  exact summable_sum fun e _ => summable_hit_shift A e

theorem summable_pool_shift (W A : Finset G) (y : G) :
    Summable (fun m => (pool W A (m+y) : ℝ)) :=
  (Equiv.addRight y).summable_iff.mpr (summable_pool W A)

theorem summable_contrast (W A : Finset G) (y : G) :
    Summable (fun m => (contrast W A y m : ℝ)) := by
  simpa only [contrast, Int.cast_sub] using
    (summable_pool_shift W A y).sub (summable_pool W A)

theorem summable_contrast_abs (W A : Finset G) (y : G) :
    Summable (fun m => |(contrast W A y m : ℝ)|) :=
  (summable_contrast W A y).abs

theorem loss_nonneg (W A : Finset G) (y m : G) : 0 ≤ loss W A y m := by
  rw [loss,sub_nonneg,contrast_real]
  exact Finset.abs_sum_le_sum_abs _ _

theorem summable_shift_difference (A : Finset G) (y e : G) :
    Summable (fun m => |hit A (m+e+y)-hit A (m+e)|) :=
  (Equiv.addRight e).summable_iff.mpr (summable_hit_difference A y)

theorem shift_difference_sum (A : Finset G) (y e : G) :
    (∑' m, |hit A (m+e+y)-hit A (m+e)|) = 2*(crossings A y : ℝ) :=
  ((Equiv.addRight e).tsum_eq (fun m => |hit A (m+y)-hit A m|)).trans
    (hit_difference_sum A y)

theorem summable_loss (W A : Finset G) (y : G) :
    Summable (loss W A y) :=
  (summable_sum (fun e _ => summable_shift_difference A y e)).sub
    (summable_contrast_abs W A y)

theorem loss_sum (W A : Finset G) (y : G) :
    (∑' m, loss W A y m) =
      2*(W.card : ℝ)*(crossings A y : ℝ) - ∑' m, |(contrast W A y m : ℝ)| := by
  unfold loss
  rw [Summable.tsum_sub (summable_sum (fun e _ => summable_shift_difference A y e))
      (summable_contrast_abs W A y),
    Summable.tsum_finsetSum (fun e _ => summable_shift_difference A y e)]
  simp_rw [shift_difference_sum]
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

end Lattice.PatternLoss
