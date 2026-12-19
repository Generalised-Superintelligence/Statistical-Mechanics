module
public import Lattice.PatternLossPool
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical BigOperators
open Lattice.Pattern Lattice.Crystal
namespace Lattice.PatternLoss

variable {G : Type*} [AddCommGroup G]

def variation (f : G → ℝ) (y : G) : ℝ :=
  ∑' m, |f (m+y) - f m|

theorem summable_variation {f : G → ℝ} (hf : Summable f) (y : G) :
    Summable (fun m => |f (m+y)-f m|) :=
  (((Equiv.addRight y).summable_iff.mpr hf).sub hf).abs

theorem variation_subadditive {f : G → ℝ} (hf : Summable f) (y z : G) :
    variation f (y+z) ≤ variation f y + variation f z := by
  unfold variation
  have h := summable_variation hf z
  have hs : Summable (fun m => |f (m+y+z)-f (m+y)|) :=
    (Equiv.addRight y).summable_iff.mpr h
  have heq : (∑' m, |f (m+y+z)-f (m+y)|) = ∑' m, |f (m+z)-f m| :=
    (Equiv.addRight y).tsum_eq (fun m => |f (m+z)-f m|)
  calc
    _ ≤ ∑' m, (|f (m+y+z)-f (m+y)| + |f (m+y)-f m|) :=
      Summable.tsum_le_tsum (fun m => by
        rw [← add_assoc]
        exact abs_sub_le _ _ _) (summable_variation hf (y+z))
        (hs.add (summable_variation hf y))
    _ = _ := by rw [Summable.tsum_add hs (summable_variation hf y),heq,add_comm]

theorem variation_nsmul {f : G → ℝ} (hf : Summable f) (y : G) (k : ℕ) :
    variation f (k • y) ≤ (k : ℝ)*variation f y := by
  induction k with
  | zero => simp [variation]
  | succ k ih =>
    rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    exact (variation_subadditive hf _ _).trans (add_le_add ih le_rfl)

theorem variation_comparison {f g : G → ℝ} (hf : Summable f)
    (hg : Summable g) (y : G) :
    variation g y ≤ variation f y + 2*(∑' m, |f m-g m|) := by
  have hs : Summable (fun m => |f m-g m|) := (hf.sub hg).abs
  have hs' : Summable (fun m => |f (m+y)-g (m+y)|) :=
    (Equiv.addRight y).summable_iff.mpr hs
  have heq : (∑' m, |f (m+y)-g (m+y)|) = ∑' m, |f m-g m| :=
    (Equiv.addRight y).tsum_eq (fun m => |f m-g m|)
  unfold variation
  calc
    _ ≤ ∑' m, (|f (m+y)-g (m+y)| + |f (m+y)-f m| + |f m-g m|) :=
      Summable.tsum_le_tsum (fun m => by
        calc
          _ ≤ |g (m+y)-f (m+y)| + |f (m+y)-g m| := abs_sub_le _ _ _
          _ ≤ |g (m+y)-f (m+y)| + (|f (m+y)-f m|+|f m-g m|) :=
            add_le_add le_rfl (abs_sub_le _ _ _)
          _ = _ := by rw [abs_sub_comm (g (m+y)),add_assoc])
        (summable_variation hg y) ((hs'.add (summable_variation hf y)).add hs)
    _ = _ := by
      rw [Summable.tsum_add (hs'.add (summable_variation hf y)) hs,
        Summable.tsum_add hs' (summable_variation hf y),heq]
      ring

variable [DecidableEq G]

theorem contrast_variation (W A : Finset G) (y : G) :
    variation (fun m => (pool W A m : ℝ)) y = ∑' m, |(contrast W A y m : ℝ)| := by
  simp [variation,contrast]

theorem hit_scaled_variation (W A : Finset G) (y : G) :
    variation (fun m => (W.card : ℝ)*hit A m) y = 2*(W.card : ℝ)*(crossings A y : ℝ) := by
  unfold variation
  simp_rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg W.card : (0:ℝ) ≤ W.card)]
  rw [tsum_mul_left,hit_difference_sum]
  ring

theorem pool_error (W A : Finset G) :
    (∑' m, |(pool W A m : ℝ)-(W.card : ℝ)*hit A m|) ≤
      2*(∑ e ∈ W, (crossings A e : ℝ)) := by
  have hdiff : ∀ m : G, (pool W A m : ℝ)-(W.card : ℝ)*hit A m =
      ∑ e ∈ W, (hit A (m+e)-hit A m) := by
    intro m
    rw [pool_real,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  calc
    _ ≤ ∑' m, ∑ e ∈ W, |hit A (m+e)-hit A m| :=
      Summable.tsum_le_tsum (fun m => by rw [hdiff]; exact Finset.abs_sum_le_sum_abs _ _)
        ((summable_pool W A).sub ((summable_hit A).mul_left (W.card : ℝ))).abs
        (summable_sum fun e _ => summable_hit_difference A e)
    _ = _ := by
      rw [Summable.tsum_finsetSum (fun e _ => summable_hit_difference A e)]
      simp_rw [hit_difference_sum]
      rw [Finset.mul_sum]

end Lattice.PatternLoss
