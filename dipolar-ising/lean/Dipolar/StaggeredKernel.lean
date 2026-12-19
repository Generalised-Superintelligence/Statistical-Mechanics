module

public import Dipolar.PulseScaling

/-!
# Leading coefficient of the staggered kernel and control of all remaining modes
-/

@[expose] public section
noncomputable section
open Real Set Filter Topology MeasureTheory
open Dipolar.Wave Dipolar.Periodization Dipolar.PhysicalMix
open scoped FourierTransform
open Dipolar.HalfModes
open Dipolar.PulseScaling (factor)
open Dipolar.KernelBounds
namespace Dipolar.StaggeredKernel

theorem far :
    Tendsto (fun n : ℕ => factor n * remainder n) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have q : exp (-2*π) < 1 := by rw [exp_lt_one_iff]; linarith only [pi_pos]
  have k : 0 < kernel true 1 := by simpa using kernel_pos true 0
  have l := (tendsto_pow_const_mul_const_pow_of_lt_one 2 (exp_pos _).le q).const_mul
    (4 * exp π * (scale * kernel true 1))
  rw [mul_zero] at l
  refine squeeze_zero' ?_ ?_ l
  · filter_upwards with n
    push_cast
    exact mul_nonneg (by unfold factor; positivity) (bound n).1
  filter_upwards [eventually_ge_atTop 1] with n t
  push_cast
  have p : (1:ℝ) ≤ n := by exact_mod_cast t
  have h : √((n:ℝ)+1) ≤ 2*n :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [p]⟩
  have u : ((n:ℝ)+1)*√((n:ℝ)+1) ≤ 4*(n:ℝ)^2 := by
    calc
      _ ≤ (2*(n:ℝ))*(2*n) :=
        mul_le_mul (by linarith only [p]) h (sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  refine le_trans (mul_le_mul_of_nonneg_left (bound n).2 (by unfold factor; positivity)) ?_
  unfold factor
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u (exp_pos _).le)
    (by have := scale_pos; positivity)) ?_
  apply le_of_eq
  have e : exp (π*(n+1)) * exp (-3*π)^n = exp π * exp (-2*π)^n := by
    rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add]
    congr 1
    ring
  calc
    _ = 4 * (n:ℝ)^2 * (scale * kernel true 1) * (exp (π*(n+1)) * exp (-3*π)^n) := by ring
    _ = _ := by rw [e]; ring

theorem leading :
    Tendsto (fun n : ℕ => factor n * kernel true n) atTop (𝓝 (2*π*√2)) := by
  have h := ((PulseScaling.asymptotic.const_mul 2).add far).div_const scale
  have r : √(1/2) = √2/2 := by
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1),Real.sqrt_one]
    field_simp
    norm_num
  rw [add_zero,r,show 2*(√2/2*(1/(16*π)))/scale = 2*π*√2 by
    unfold scale;field_simp;ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n p
  have t := HalfModes.split (show (0:ℝ) < n by positivity)
  rw [div_eq_iff scale_pos.ne',show 2*(factor n*main n)+factor n*remainder n =
    factor n*(2*main n+remainder n) by ring,← t]
  ring

theorem shifted :
    Tendsto (fun n : ℕ => factor n / factor (n+1)) atTop (𝓝 (exp (-π))) := by
  have t := tendsto_natCast_div_add_atTop (1:ℝ)
  have k := (t.mul t.sqrt).mul_const (exp (-π))
  rw [Real.sqrt_one,one_mul,one_mul] at k
  refine k.congr' (Eventually.of_forall fun n => ?_)
  change ((n:ℝ)/(n+1) * √((n:ℝ)/(n+1))) * exp (-π) = factor n / factor (n+1)
  unfold factor
  rw [Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ n+1),
    show π*((n:ℝ)+1) = π*n+π by ring,exp_add,exp_neg]
  field_simp

end Dipolar.StaggeredKernel
