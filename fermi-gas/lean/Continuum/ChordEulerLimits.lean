module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Endpoint cancellation for the chord kernel

The substitution $t=2x$ removes the factor two. The derivative of the
primitive is the rescaled kernel plus the integrable Euler-log term.
-/

@[expose] public section
open Filter Set Topology Real MeasureTheory
open scoped Topology

namespace Continuum.ChordEuler

noncomputable section

def unitKernel (t : ℝ) : ℝ :=
  t * Real.exp (-t) / (1 - Real.exp (-t))^2 - Real.exp (-t) / t

def primitive (t : ℝ) : ℝ :=
  -(t * Real.exp (-t)) / (1 - Real.exp (-t)) +
    Real.log (1 - Real.exp (-t)) - Real.exp (-t) * Real.log t

def logDensity (t : ℝ) : ℝ := Real.log t * Real.exp (-t)

private lemma gap_pos {t : ℝ} (ht : 0 < t) : 0 < 1 - Real.exp (-t) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_iff_pos.mpr ht))

lemma unitKernel_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ unitKernel t := by
  have hp := gap_pos ht
  have hs : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
  have hsq : (1 - Real.exp (-t))^2 ≤ t^2 :=
    pow_le_pow_left₀ hp.le hs 2
  unfold unitKernel
  rw [sub_nonneg, div_le_div_iff₀ ht (sq_pos_of_pos hp)]
  have he := Real.exp_pos (-t)
  nlinarith [mul_le_mul_of_nonneg_left hsq he.le]

lemma primitive_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt primitive (unitKernel t + logDensity t) t := by
  have hp : 1 - Real.exp (-t) ≠ 0 := (gap_pos ht).ne'
  have he : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
    convert (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg using 1 <;> first | rfl | ring
  have hg : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (Real.exp (-t)) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub he using 1; simp
  have hquot := (((hasDerivAt_id t).mul he).neg).div hg hp
  have hlog := hg.log hp
  have hlast := he.mul (Real.hasDerivAt_log ht.ne')
  convert (hquot.add hlog).sub hlast using 1
  · rfl
  · simp only [unitKernel, logDensity, Pi.neg_apply, Pi.mul_apply, id_eq, inv_eq_one_div]
    field_simp
    ring

lemma unitKernel_continuousOn : ContinuousOn unitKernel (Ioi 0) := by
  unfold unitKernel
  refine ContinuousOn.sub ?_ ?_
  · refine (continuous_id.mul (Real.continuous_exp.comp continuous_neg)).continuousOn.div
      (((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).pow 2).continuousOn)
      (fun t ht => by
        change (1 - Real.exp (-t))^2 ≠ 0
        exact pow_ne_zero _ (gap_pos ht).ne')
  · exact (Real.continuous_exp.comp continuous_neg).continuousOn.div continuous_id.continuousOn
      (fun t ht => ne_of_gt ht)

lemma logDensity_continuousOn : ContinuousOn logDensity (Ioi 0) := by
  unfold logDensity
  exact (Real.continuousOn_log.mono (fun x hx => ne_of_gt hx)).mul
    (Real.continuous_exp.comp continuous_neg).continuousOn

private lemma gap_ratio_zero :
    Tendsto (fun t : ℝ => (1 - Real.exp (-t)) / t) (𝓝[>] 0) (𝓝 1) := by
  have he : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-1) 0 := by
    convert (Real.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_id (0 : ℝ)).neg using 1 <;> first | rfl | norm_num
  have h : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) 1 0 := by
    convert (hasDerivAt_const (0 : ℝ) 1).sub he using 1; norm_num
  have hs : Tendsto (fun t : ℝ => t⁻¹ * (1 - Real.exp (-t))) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [zero_add, neg_zero, Real.exp_zero, sub_self, sub_zero, smul_eq_mul] using
      h.tendsto_slope_zero
  exact (hs.congr (fun t => by ring)).mono_left
    (nhdsWithin_mono 0 fun t ht => ne_of_gt ht)

lemma primitive_zero :
    Tendsto primitive (𝓝[>] 0) (𝓝 (-1 : ℝ)) := by
  let w : ℝ → ℝ := fun t => (1 - Real.exp (-t)) / t
  have hw : Tendsto w (𝓝[>] 0) (𝓝 1) := gap_ratio_zero
  have he : Tendsto (fun t : ℝ => Real.exp (-t)) (𝓝[>] 0) (𝓝 1) := by
    have h : ContinuousWithinAt (fun t : ℝ => Real.exp (-t)) (Ioi 0) 0 := by fun_prop
    simpa [ContinuousWithinAt] using h
  have hfirst : Tendsto (fun t : ℝ => -Real.exp (-t) / w t) (𝓝[>] 0) (𝓝 (-1 : ℝ)) := by
    convert he.neg.div hw one_ne_zero using 1; norm_num
  have hlog : Tendsto (fun t : ℝ => Real.log (w t)) (𝓝[>] 0) (𝓝 0) := by
    convert (Real.continuousAt_log one_ne_zero).tendsto.comp hw using 1 <;> first | rfl | simp
  have htlog : Tendsto (fun t : ℝ => Real.log t * t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have hlast : Tendsto (fun t : ℝ => w t * (Real.log t * t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hw.mul htlog
  have hsum := (hfirst.add hlog).add hlast
  rw [add_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htp : 0 < t := ht
  have hp := gap_pos htp
  change -Real.exp (-t) / w t + Real.log (w t) + w t * (Real.log t * t) = primitive t
  unfold w primitive
  rw [Real.log_div hp.ne' htp.ne']
  field_simp
  ring

lemma primitive_top : Tendsto primitive atTop (𝓝 (0 : ℝ)) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero
  have hg : Tendsto (fun t : ℝ => 1 - Real.exp (-t)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub he
  have hte : Tendsto (fun t : ℝ => t * Real.exp (-t)) atTop (𝓝 0) := by
    simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hfirst : Tendsto (fun t : ℝ => -(t * Real.exp (-t)) / (1 - Real.exp (-t))) atTop (𝓝 0) := by
    convert hte.neg.div hg one_ne_zero using 1; norm_num
  have hlog : Tendsto (fun t : ℝ => Real.log (1 - Real.exp (-t))) atTop (𝓝 0) := by
    convert (Real.continuousAt_log one_ne_zero).tendsto.comp hg using 1 <;> first | rfl | simp
  have hlast : Tendsto (fun t : ℝ => Real.exp (-t) * Real.log t) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hte
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      exact mul_nonneg (Real.exp_pos _).le (Real.log_nonneg ht)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      simpa [mul_comm] using
        mul_le_mul_of_nonneg_right (Real.log_le_self (by linarith : 0 ≤ t)) (Real.exp_pos (-t)).le
  convert (hfirst.add hlog).sub hlast using 1 <;> first | rfl | norm_num

end

end Continuum.ChordEuler
