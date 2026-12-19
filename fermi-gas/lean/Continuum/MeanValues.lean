module

public import Continuum.LocalPairing

/-!
# Pointwise representation and uniform bounds for ball averages
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace FourierTransform
open scoped ComplexConjugate InnerProductSpace FourierTransform SchwartzMap Classical Pointwise
open Continuum.Multipliers (Acts)
open Continuum.ZeroExtension (mark)
open Continuum.FourierRows (phase wave)
open Metric
open Continuum.WholeSpace (Full translate reflect angular frequency modulate)
open Continuum.BoundedMultiplier (op Bound)
open Continuum.SpatialCut (cut)
open Continuum.FrequencyCut (band moved)
open Continuum.BandSupport (InBand)
open scoped ENNReal
open Continuum.BallMean (smooth mass)
namespace Continuum.MeanValues

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {f g : Full E} {a : E} {U V : Set E}

variable {r M : ℝ}

variable {s : Set E}

theorem double (f : Full E) (d : volume s < ∞) (r : ℝ) :
    Integrable (Function.uncurry fun x a => f (x+a))
      ((volume.restrict s).prod (volume.restrict (ball (0 : E) r))) := by
  let b := ball (0 : E) r
  have : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using d⟩
  have : IsFiniteMeasure (volume.restrict b) := ⟨by simpa [b] using
    (measure_ball_lt_top (μ := volume) (x := (0 : E)) (r := r))⟩
  have t' : StronglyMeasurable (fun p : E × E => f (p.1+p.2)) :=
    (Lp.stronglyMeasurable f).comp_measurable (measurable_fst.add measurable_snd)
  refine ((memLp_two_iff_integrable_sq_norm t'.aestronglyMeasurable).mpr ?_).integrable
    (by norm_num)
  · have t : StronglyMeasurable (fun p : E × E => ‖f (p.1+p.2)‖^2) :=
      (t'.measurable.norm.pow_const 2).stronglyMeasurable
    have i (x : E) : Integrable (fun a => ‖f (x+a)‖^2) := by
      refine ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
        (Lp.memLp (translate x f))).congr ?_
      filter_upwards [WholeSpace.slide x f] with a h
      rw [h,add_comm]
    refine (integrable_prod_iff t.aestronglyMeasurable).mpr
      ⟨ae_of_all _ (fun x => (i x).restrict),?_⟩
    refine (integrable_const (‖f‖^2)).mono'
      (t.norm.integral_prod_right'.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    simp only [Real.norm_eq_abs,abs_pow,abs_norm]
    rw [abs_of_nonneg (integral_nonneg (fun y => sq_nonneg ‖f (x+y)‖))]
    refine (integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => sq_nonneg _)
      (i x)).trans ?_
    rw [← WholeSpace.norm_translate x f,← HilbertRows.square]
    exact le_of_eq (integral_congr_ae (by
      filter_upwards [WholeSpace.slide x f] with a h
      rw [h,add_comm]))

theorem average (f : Full E) (r : ℝ) :
    smooth r f =ᵐ[volume] fun x => (mass E r)⁻¹ • ∫ a in ball (0 : E) r, f (x+a) := by
  have h : ⇑(∫ a in ball (0 : E) r, translate a f : Full E) =ᵐ[volume]
      fun x => ∫ a in ball (0 : E) r, f (x+a) := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ d => LocalPairing.finite _ d)
      (fun _ _ d => (double f d r).integral_prod_left) (fun t m d => ?_)
    rw [LocalPairing.mean f m d r]
    exact (integral_integral_swap (double f d r)).symm
  filter_upwards [Lp.coeFn_smul (mass E r)⁻¹
    (∫ a in ball (0 : E) r, translate a f),h] with x v w
  rw [BallMean.smooth,v,Pi.smul_apply,w]

theorem bound (p : 0 < r) (f : Full E) :
    Bound volume (smooth r f) ((Real.sqrt (mass E r))⁻¹*‖f‖) := by
  have b := BallMean.positive E p
  refine ⟨by positivity,Lp.aestronglyMeasurable _,?_⟩
  filter_upwards [average f r] with x t
  rw [t,LocalPairing.shift f x,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr b)]
  refine (mul_le_mul_of_nonneg_left (LocalPairing.norm _ measurableSet_ball measure_ball_lt_top)
    (inv_pos.mpr b).le).trans ?_
  rw [WholeSpace.norm_translate,← mul_assoc]
  change (mass E r)⁻¹*Real.sqrt (mass E r)*‖f‖ ≤ _
  have h := Real.sq_sqrt b.le
  have e : 0 < Real.sqrt (mass E r) := by positivity
  exact le_of_eq (congrArg (· * ‖f‖) (by field_simp; exact h))

theorem upper (p : 0 < r) (h : ∀ᵐ x ∂volume, (f x).re ≤ M) :
    ∀ᵐ x ∂volume, (smooth r f x).re ≤ M := by
  have b := BallMean.positive E p
  filter_upwards [average f r] with x v
  have d : volume (ball (0 : E) r) < ∞ := measure_ball_lt_top
  have a := LocalPairing.shifted f d x
  rw [v,Complex.real_smul,Complex.re_ofReal_mul]
  change (mass E r)⁻¹ * RCLike.re (∫ y in ball (0 : E) r, f (x+y)) ≤ M
  rw [← integral_re a,inv_mul_le_iff₀ b]
  refine le_trans (integral_mono_ae a.re (integrableOn_const d.ne)
    (ae_restrict_of_ae ((measurePreserving_add_left volume x).quasiMeasurePreserving.ae h))) ?_
  rw [setIntegral_const,smul_eq_mul]
  exact le_rfl

end Continuum.MeanValues
