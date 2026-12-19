module

public import Lattice.PulseScaling
public import Continuum.ChordEuler
public import Continuum.LogisticWindow
public import Continuum.AngleTerm

/-!
# Replacing the exponential cutoff by the Cauchy cutoff
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped Classical
open Continuum.ChordEuler (logDensity unitKernel)
open Continuum.SinhWindow (weight)
open Continuum.ExponentialChord (rise)
open Continuum.RayDeficit (finitePart centered)
open Lattice.PulseKernel (value)
open Lattice.PulseLine (phi)
open Lattice.PulseIntegral (density total)
open Lattice.LayerTransfer (variance)
namespace Lattice.EdgeEuler

variable {t : ℝ}

def delta (t : ℝ) := (exp (-t)-(1+t^2)⁻¹)/t

def primitive (t : ℝ) := (exp (-t)-1)*log t + log (1+t^2)/2

theorem bound (ht : 0 < t) : |delta t| ≤ 2*(1+t^2)⁻¹ := by
  rw [delta,abs_div,abs_of_pos ht,← div_eq_mul_inv,div_le_div_iff₀ ht (by positivity)]
  nth_rw 2 [← abs_of_pos (show (0:ℝ) < 1+t^2 by positivity)]
  rw [← abs_mul]
  rw [sub_mul,inv_mul_cancel₀ (by positivity)]
  have p : t*exp (-t) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
    linarith [add_one_le_exp t]
  have e : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  apply abs_le.mpr
  constructor
  · nlinarith [add_one_le_exp (-t),mul_nonneg (exp_pos (-t)).le (sq_nonneg t)]
  · nlinarith [mul_le_mul_of_nonneg_right p ht.le]

theorem integrable : IntegrableOn delta (Ioi 0) := by
  refine (integrable_inv_one_add_sq.integrableOn.const_mul (2:ℝ)).mono'
    (Measurable.aestronglyMeasurable (by unfold delta;fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs]
  exact bound ht

theorem derivative (ht : 0 < t) :
    HasDerivAt primitive (delta t-logDensity t) t := by
  have he : HasDerivAt (fun x : ℝ => exp (-x)) (-exp (-t)) t := by
    convert (hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg using 1 <;> first | rfl | ring
  have h := ((he.sub_const 1).mul (hasDerivAt_log ht.ne')).add
    (((((hasDerivAt_id t).pow 2).const_add 1).log (by simp; positivity)).div_const 2)
  convert h using 1
  · rfl
  · simp only [delta,logDensity,Pi.pow_apply,id_eq]
    field_simp
    ring

theorem start : ContinuousWithinAt primitive (Ici 0) 0 := by
  rw [← continuousWithinAt_Ioi_iff_Ici,ContinuousWithinAt]
  have z : Tendsto (fun t : ℝ => log t * t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have u : Tendsto (fun t : ℝ => (exp (-t)-1)*log t) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have j := z.norm
    rw [norm_zero] at j
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ j
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    have p : 0 < t := ht
    rw [sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos p,
      mul_comm (|log t|)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [abs_of_nonpos (sub_nonpos.mpr (exp_le_one_iff.mpr (by linarith)))]
    linarith [add_one_le_exp (-t)]
  have c : ContinuousAt (fun t : ℝ => log (1+t^2)/2) 0 := by fun_prop (disch := norm_num)
  unfold primitive
  simpa using u.add (c.continuousWithinAt (s := Ioi 0) |>.tendsto)

theorem infinity : Tendsto primitive atTop (𝓝 0) := by
  have p : Tendsto (fun t : ℝ => t*exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have u : Tendsto (fun t : ℝ => exp (-t)*log t) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ p
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with t h
      exact mul_nonneg (exp_pos _).le (log_nonneg h)
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with t h
      rw [mul_comm t]
      exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos (zero_lt_one.trans_le h)]) (exp_pos _).le
  have v : Tendsto (fun t : ℝ => log (1+(t⁻¹)^2)/2) atTop (𝓝 0) := by
    have c : ContinuousAt (fun t : ℝ => log (1+t^2)/2) 0 := by fun_prop (disch := norm_num)
    simpa [Function.comp_def] using c.tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [← add_zero (0:ℝ)]
  refine (u.add v).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [primitive,show 1+(t⁻¹)^2 = (1+t^2)/t^2 by field_simp;ring,
    log_div (by positivity) (by positivity),log_pow]
  norm_num
  ring

theorem integral_delta : (∫ t in Ioi (0:ℝ), delta t) = -eulerMascheroniConstant := by
  have j := integral_Ioi_of_hasDerivAt_of_tendsto start (fun _ h => derivative h)
    (integrable.sub Continuum.ChordEuler.integrable_logDensity) infinity
  rw [integral_sub integrable Continuum.ChordEuler.integrable_logDensity,
    Continuum.ChordEuler.integral_logDensity] at j
  simp [primitive] at j
  linarith

end Lattice.EdgeEuler
