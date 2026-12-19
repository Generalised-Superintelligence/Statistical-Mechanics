module

public import Dipolar.StaggeredSelection

/-!
# Analytic bounds at the exceptional checkerboard crossing
-/

@[expose] public section
noncomputable section
open Real Filter MeasureTheory
open Dipolar.PhysicalMix Dipolar.Periodization Dipolar.KernelBounds
open Dipolar.StrongPlaquette Dipolar.RectangleSplit
open Dipolar.WidthKernel Dipolar.Moments
open Dipolar.WallSeries (line)
open Dipolar.GibbsStability (exchange)
open scoped Classical
namespace Dipolar.StaggeredMargin

private def truncation : List ExactPowers.Term :=
  [(1,-1),(2,2),(5,-2),(10,2),(17,-2),(26,2),(37,-2),(50,2),(65,-2),
   (82,2),(101,-2),(122,2),(145,-2),(170,2),(197,-2)]

set_option maxHeartbeats 1600000 in
theorem first : kernel true 1 < 4278/10000 := by
  have h := WallConstants.transverse (by norm_num : (1:ℝ) ≤ 1)
  have e : ExactPowers.value truncation = WallConstants.term 1 0 -
      2 * ∑ n ∈ Finset.range 15, WallConstants.term 1 n := by
    rw [show (1:ℝ) = ↑(1:ℕ) by norm_num]
    simp only [WallConstants.power,Finset.sum_range_succ]
    norm_num [ExactPowers.value,truncation]
    ring
  have a : -427800000 < ExactPowers.certificate truncation := by decide +kernel
  have b := ExactPowers.bound truncation
  have c : (-427800000:ℝ) < ExactPowers.certificate truncation := by exact_mod_cast a
  norm_num [ExactPowers.scale] at b
  have u := WallConstants.paired (by norm_num : (1:ℝ) ≤ 1) 15
  norm_num at u
  rw [h.2,← h.1.sum_add_tsum_nat_add 15]
  linarith only [e,b,c,u]

private lemma pointwise {t : Space} (a : 0 < amplitude true t) (p : 0 < ratio true t)
    (b : ratio true t ≤ 1/20) :
    WallMargin.net t ≤ 2 * (amplitude true t * ratio true t ^ 1) := by
  let r := ratio true t
  have v : 0 < r := p
  have u : 0 < 1-r := by unfold r; linarith only [b]
  calc
    _ = amplitude true t * r * ((2-3*r-2*r^2-r^4)/((1+r^2)*(1+r^3))) := by
      unfold WallMargin.net weight profile
      change 3 * (amplitude true t / (1-r)^2 * ((1-r^2)/(1+r^2))) -
        2 * (amplitude true t / (1-r)^2 * ((1-r^3)/(1+r^3))) - amplitude true t = _
      field_simp
      ring
    _ ≤ amplitude true t * r * 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_iff₀ (by positivity)]
      linarith only [v,pow_pos v 2,pow_pos v 3,pow_pos v 4,pow_pos v 5]
    _ = _ := by unfold r; ring

theorem net :
    2*kernel true 2 - 13/4*kernel true 3 ≤ exchange true 2 - kernel true 1 ∧
    exchange true 2 - kernel true 1 ≤ 2*kernel true 2 := by
  have u := representation true 1
  have v := representation true 2
  rw [show (↑(1:ℕ):ℝ)+1 = 2 by norm_num] at u
  rw [show (↑(2:ℕ):ℝ)+1 = 3 by norm_num] at v
  have s := (PhysicalMix.term_integrable true 1).const_mul (2:ℝ)
  have t := (PhysicalMix.term_integrable true 2).const_mul (13/4:ℝ)
  rw [WallMargin.value,u,v,← integral_const_mul,← integral_const_mul,← integral_sub s t]
  constructor
  · apply integral_mono_ae (s.sub t) WallMargin.finite
    filter_upwards [valid true,half_gap] with p k w
    exact WallMargin.pointwise k.1 k.2.1 (w.trans StaggerBound.exp_bound)
  apply integral_mono_ae WallMargin.finite s
  filter_upwards [valid true,half_gap] with p k w
  exact pointwise k.1 k.2.1 (w.trans StaggerBound.exp_bound)

theorem line_bounds {n : ℕ} (p : 2 ≤ n) :
    399/100 * kernel true n ≤ line n ∧ line n ≤ 4 * kernel true n := by
  have e : kernel true n = ∫ x, amplitude true x * ratio true x^(n-1) ∂law true := by
    simpa only [Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one,sub_add_cancel]
      using representation true (n-1)
  have g := PhysicalMix.term_integrable true (n-1)
  have k := WallSeries.finite (show 0 < n by omega)
  rw [WallSeries.line,e,← integral_const_mul,← integral_const_mul]
  constructor
  · apply integral_mono_ae (g.const_mul _) (k.const_mul _)
    filter_upwards [valid true,half_gap] with x a h
    have v : ratio true x ^ n ≤ (1/20:ℝ)^2 :=
      (pow_le_pow_of_le_one a.2.1.le a.2.2.le p).trans
        (pow_le_pow_left₀ a.2.1.le (h.trans StaggerBound.exp_bound) _)
    have hpos := a.2.1
    rw [WallSeries.value,← mul_div_assoc,le_div_iff₀ (by positivity)]
    have r := mul_le_mul_of_nonneg_left v (mul_nonneg a.1.le (pow_nonneg a.2.1.le (n-1)))
    linarith only [r, mul_nonneg a.1.le (pow_nonneg a.2.1.le (n-1))]
  rw [← integral_const_mul]
  apply integral_mono_ae (k.const_mul _) (g.const_mul _)
  filter_upwards [valid true] with x a
  have b := a.1
  have c := a.2.1
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact div_le_self (by positivity) (by linarith only [pow_pos c n])

end Dipolar.StaggeredMargin
