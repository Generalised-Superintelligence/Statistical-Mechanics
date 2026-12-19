module

public import Dipolar.Moments

/-!
# Real-space formula for the width interaction

The distance to the nearest multiple of 2h is a triangle wave.
After shifting by h, its complement is the same wave. This realizes
the Laplace integral defining the widths as a direct sum against
the physical kernel, for both parities.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Dipolar.PhysicalMix Dipolar.WidthKernel
open Dipolar.Periodization (kernel)
open Dipolar.Moments (D weight)

namespace Dipolar.TriangleDistance

def gap (h n : ℕ) := min (n%(2*h)) (2*h - n%(2*h))
def factor (h n : ℕ) : ℝ := gap h (n+1)

variable {h n : ℕ} {x : ℝ}

theorem bound (h n : ℕ) : gap h n ≤ h := by unfold gap;omega

theorem complement (p : 0 < h) (n : ℕ) : gap h (n+h) + gap h n = h := by
  have l := Nat.mod_lt n (show 0 < 2*h by omega)
  have e : (n+h)%(2*h) = (n%(2*h)+h)%(2*h) := by rw [Nat.mod_add_mod]
  unfold gap
  rw [e]
  rcases le_or_gt h (n%(2*h)) with t|t
  · rw [Nat.mod_eq_sub_mod (by omega : n%(2*h)+h ≥ 2*h),Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem initial (t : n < h) : factor h n = n+1 := by
  unfold factor gap
  rw [Nat.mod_eq_of_lt (by omega : n+1 < 2*h),min_eq_left (by omega)]
  push_cast
  rfl

theorem shifted (p : 0 < h) (n : ℕ) :
    (↑(n+h:ℕ):ℝ)+1-factor h (n+h) = n+1+factor h n := by
  have a : factor h (n+h) + factor h n = h := by
    unfold factor
    rw [add_right_comm n h 1,← Nat.cast_add,complement p]
  push_cast
  linarith only [a]

theorem sum (p : 0 < h) (u : 0 < x) (v : x < 1) :
    HasSum (fun n => factor h n * x^n) ((1/(1-x)^2) * profile x h) := by
  have a := Moments.linear_series u v
  have b : Summable (fun n => factor h n * x^n) :=
    .of_nonneg_of_le (fun n => by unfold factor; positivity)
      (fun n => mul_le_mul_of_nonneg_right
        (show factor h n ≤ h by unfold factor;exact_mod_cast bound h (n+1)) (pow_nonneg u.le _))
      ((summable_geometric_of_lt_one u.le v).mul_left (h:ℝ))
  let f (n : ℕ) := (n+1:ℝ)*x^n - factor h n*x^n
  have d : Summable f := a.summable.sub b
  have e := d.sum_add_tsum_nat_add h
  have z : ∑ n ∈ range h, f n = 0 := by
    apply sum_eq_zero
    intro n t
    unfold f
    rw [initial (mem_range.mp t),sub_self]
  have y (n : ℕ) : f (n+h) = x^h*((n+1:ℝ)*x^n + factor h n*x^n) := by
    unfold f
    rw [← sub_mul,shifted p,pow_add]
    ring
  rw [z,zero_add] at e
  simp_rw [y] at e
  unfold f at e
  rw [tsum_mul_left,a.summable.tsum_add b,a.summable.tsum_sub b,a.tsum_eq] at e
  refine b.hasSum_iff.mpr ?_
  rw [profile,← mul_div_assoc,eq_div_iff (by positivity : (1+x^h) ≠ 0)]
  linarith only [e]

theorem absolute (alt : Bool) (h : ℕ) : Summable (fun n : ℕ => factor h n * kernel alt (n+1)) :=
  .of_nonneg_of_le (fun n => mul_nonneg (by unfold factor;positivity) (KernelBounds.kernel_pos alt n).le)
    (fun n => mul_le_mul_of_nonneg_right (show factor h n ≤ h by unfold factor;exact_mod_cast bound h (n+1))
      (KernelBounds.kernel_pos alt n).le)
    ((KernelBounds.kernel_sum alt).mul_left (h:ℝ))

theorem series (alt : Bool) (p : 0 < h) :
    HasSum (fun n : ℕ => kernel alt (n+1) * gap h (n+1)) (D alt h) := by
  have i := (Moments.data alt).integrable h
  have k : 0 ≤ᵐ[law alt] (fun t => weight alt t * profile (ratio alt t) h) :=
    (Moments.weighted_valid alt).mono (fun _ ht => mul_nonneg ht.1.le
      (profile_bounds ht.2.1 ht.2.2 h).1)
  have e := Moments.transform alt (factor h) (fun t => weight alt t * profile (ratio alt t) h)
    (fun _ => by unfold factor;positivity) (by
      filter_upwards [valid alt] with t ht
      have z := (sum p ht.2.1 ht.2.2).mul_left (amplitude alt t)
      rw [weight,div_eq_mul_one_div, mul_assoc]
      exact z.congr_fun (fun _ => by ring))
  have a := absolute alt h
  have u (n : ℕ) : 0 ≤ factor h n * kernel alt (n+1) :=
    mul_nonneg (by unfold factor;positivity) (KernelBounds.kernel_pos alt n).le
  rw [← ofReal_integral_eq_lintegral_ofReal i k,← ENNReal.ofReal_tsum_of_nonneg u a,
    ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae k) (tsum_nonneg u)] at e
  rw [D,widths,e]
  exact a.hasSum.congr_fun (fun n => mul_comm _ _)

end Dipolar.TriangleDistance
