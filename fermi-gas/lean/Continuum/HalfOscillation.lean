module

public import Continuum.HalfPhase
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Decay of the far endpoint in difference coordinates
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate InnerProductSpace
open scoped Real
open Continuum.Band (Dom kernel)
open Continuum.RoundWindow (reference)
open Continuum.IntervalHalf (half)
open Continuum.OffBandLog (band ell divided)
open Continuum.HalfPhase (μ square Test twist U flow)
open Continuum.TiltBound (tilt)
namespace Continuum.HalfOscillation

def oscillation (s : ℝ) (z : ℝ × ℝ) :=
  Complex.exp (↑(s * (z.1-z.2)) * Complex.I)

theorem unit (s : ℝ) (z : ℝ × ℝ) : ‖oscillation s z‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem finite {f : ℝ × ℝ → ℂ} (h : Integrable f square) (s : ℝ) :
    Integrable (fun z => oscillation s z * f z) square := by
  have m : Measurable (oscillation s) := by unfold oscillation; fun_prop
  refine h.mono (m.aestronglyMeasurable.mul h.aestronglyMeasurable) ?_
  exact ae_of_all _ fun z => by rw [norm_mul,unit,one_mul]

private def difference : StrongDual ℝ (ℝ × ℝ) :=
  (2*π)⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ)

private theorem escaping :
    Tendsto (fun s : ℝ => s • difference) atTop (cocompact (StrongDual ℝ (ℝ × ℝ))) := by
  have p : 0 < ‖difference‖ := by
    apply norm_pos_iff.mpr
    intro e
    have a := DFunLike.congr_fun e (0,1)
    simp [difference,Real.pi_ne_zero] at a
  intro S h
  obtain ⟨R,b⟩ := (Metric.mem_cocompact_iff_closedBall_compl_subset 0).mp h
  change ∀ᶠ s : ℝ in atTop, s • difference ∈ S
  filter_upwards [eventually_gt_atTop (R/‖difference‖)] with s k
  apply b
  rw [mem_compl_iff,Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs]
  exact not_le.mpr (((div_lt_iff₀ p).mp k).trans_le
    (mul_le_mul_of_nonneg_right (le_abs_self s) p.le))

theorem decay (f : ℝ × ℝ → ℂ) :
    Tendsto (fun s => ∫ z, oscillation s z * f z ∂square) atTop (𝓝 0) := by
  let X := (reference ℝ).region ×ˢ (reference ℝ).region
  have m : MeasurableSet X := (reference ℝ).measurable.prod (reference ℝ).measurable
  have d := (tendsto_integral_exp_smul_cocompact (X.indicator f) (volume.prod volume)).comp escaping
  refine d.congr' (Eventually.of_forall fun s => ?_)
  change (∫ z, Real.fourierChar (-(s • difference) z) • X.indicator f z ∂(volume.prod volume)) =
    (∫ z, oscillation s z * f z ∂square)
  rw [square,μ,Measure.prod_restrict,← integral_indicator m]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  beta_reduce
  by_cases e : z ∈ X
  · rw [indicator_of_mem e,indicator_of_mem e,Circle.smul_def,Real.fourierChar_apply,
      smul_eq_mul,oscillation]
    have h : 2*π * (-(s • difference) z) = s * (z.1-z.2) := by
      change 2*π * (-(s * ((2*π)⁻¹ * (z.2-z.1)))) = _
      field_simp
      ring
    rw [h]
  rw [indicator_of_notMem e,indicator_of_notMem e,smul_zero]

end Continuum.HalfOscillation
