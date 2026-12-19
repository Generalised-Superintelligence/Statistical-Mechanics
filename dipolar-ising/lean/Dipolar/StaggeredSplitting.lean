module

public import Dipolar.StaggeredKernel
public import Dipolar.StaggeredMargin

/-!
# Exponential splitting between successive checkerboard wall energies
-/

@[expose] public section
noncomputable section
open Real Set Filter Topology MeasureTheory
open Dipolar.Wave Dipolar.Periodization Dipolar.PhysicalMix
open scoped FourierTransform
open Dipolar.HalfModes
open Dipolar.PulseScaling (factor)
open Dipolar.KernelBounds
open Dipolar.WallSeries (line)
open Dipolar.StaggeredSelection (barrier)
namespace Dipolar.StaggeredSplitting

theorem lower {n : ℕ} (p : 0 < n) :
    4 / (1 + exp (-π)^n) * kernel true n ≤ line n := by
  have e : kernel true n = ∫ x, amplitude true x * ratio true x^(n-1) ∂law true := by
    simpa only [Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one,sub_add_cancel]
      using representation true (n-1)
  have g := PhysicalMix.term_integrable true (n-1)
  rw [WallSeries.line,e,← integral_const_mul,← integral_const_mul]
  apply integral_mono_ae (g.const_mul _) ((WallSeries.finite p).const_mul _)
  filter_upwards [valid true,half_gap] with x a h
  have t := a.2.1
  have u := a.1
  rw [WallSeries.value,div_mul_eq_mul_div,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (add_le_add_right (pow_le_pow_left₀ t.le h _) _)

theorem line_limit : Tendsto (fun n : ℕ => factor n * line n) atTop (𝓝 (8*π*√2)) := by
  have e := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-π)).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr pi_pos))
  have u := (tendsto_const_nhds (x := (4:ℝ))).div (e.const_add 1) (by norm_num)
  have t := u.mul StaggeredKernel.leading
  have v := StaggeredKernel.leading.const_mul 4
  rw [add_zero,div_one,show 4*(2*π*√2) = 8*π*√2 by ring] at t
  rw [show 4*(2*π*√2) = 8*π*√2 by ring] at v
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' t v
  · filter_upwards [eventually_gt_atTop 0] with n p
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (lower p) (by unfold factor; positivity)
  filter_upwards [eventually_ge_atTop 2] with n p
  rw [mul_left_comm 4]
  exact mul_le_mul_of_nonneg_left (StaggeredMargin.line_bounds p).2 (by unfold factor; positivity)

theorem splitting :
    Tendsto (fun n : ℕ => factor n * (barrier n - barrier (n+1))) atTop
      (𝓝 (32*π*√2*(1-exp (-π)))) := by
  have u := StaggeredKernel.shifted.mul (line_limit.comp (tendsto_add_atTop_nat 1))
  have t := (line_limit.sub u).const_mul 4
  rw [show 4 * (8*π*√2-exp (-π)*(8*π*√2)) = 32*π*√2*(1-exp (-π)) by ring] at t
  have a (n : ℕ) : barrier n = StaggeredSelection.base + 4 * line n := by
    rw [StaggeredSelection.barrier,WallSeries.line]
    unfold WallSeries.value
    ring
  refine t.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,a]
  have p : factor (n+1) ≠ 0 := by unfold factor; positivity
  field_simp
  ring

theorem ratio :
    Tendsto (fun n : ℕ => (barrier n - barrier (n+1)) /
      (32*π*√2*(1-exp (-π))*((n:ℝ)^(-(3/2:ℝ))) * exp (-π*n))) atTop (𝓝 1) := by
  have b : 0 < 1-exp (-π) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr pi_pos))
  have t := splitting.div_const (32*π*√2*(1-exp (-π)))
  rw [div_self (by positivity)] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n p
  have r : (0:ℝ) < n := by positivity
  rw [Real.rpow_neg r.le,show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add r,
    Real.rpow_one,← Real.sqrt_eq_rpow,neg_mul,Real.exp_neg (π*n),factor]
  field_simp

end Dipolar.StaggeredSplitting
