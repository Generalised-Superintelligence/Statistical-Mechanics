module

public import Continuum.BallMean
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Testing the average on measurable sets of finite volume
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
namespace Continuum.LocalPairing

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {f g : Full E} {a : E} {U V : Set E}

variable {r M : ℝ}

variable {s : Set E}

theorem finite (f : Full E) (d : volume s < ∞) : IntegrableOn (⇑f) s := by
  have : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using d⟩
  exact ((Lp.memLp f).restrict s).integrable (by norm_num)

theorem test (f : Full E) (m : MeasurableSet s) (d : volume s < ∞) :
    ⟪indicatorConstLp 2 m d.ne (1 : ℂ), f⟫_ℂ = ∫ x in s, f x := by
  rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
  simp only [RCLike.inner_apply',map_one,one_mul]

theorem norm (f : Full E) (m : MeasurableSet s) (d : volume s < ∞) :
    ‖∫ x in s, f x‖ ≤ Real.sqrt (volume.real s)*‖f‖ := by
  rw [← test f m d]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_indicatorConstLp (by norm_num) (by norm_num),norm_one,one_mul,Real.sqrt_eq_rpow]
  norm_num

theorem shifted (f : Full E) (d : volume s < ∞) (x : E) :
    IntegrableOn (fun a => f (x+a)) s := by
  refine (finite (translate x f) d).congr_fun_ae ?_
  filter_upwards [ae_restrict_of_ae (WholeSpace.slide x f)] with y h
  rw [h,add_comm]

theorem shift (f : Full E) (x : E) :
    (∫ a in s, f (x+a)) = ∫ a in s, translate x f a := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (WholeSpace.slide x f)] with y h
  rw [h,add_comm]

theorem mean (f : Full E) (m : MeasurableSet s) (d : volume s < ∞) (r : ℝ) :
    (∫ x in s, (∫ a in ball (0 : E) r, translate a f : Full E) x) =
    ∫ a in ball (0 : E) r, ∫ x in s, f (x+a) := by
  rw [← test _ m d]
  let L := innerSL ℂ (indicatorConstLp 2 m d.ne (1 : ℂ))
  change L _ = _
  rw [← L.integral_comp_comm (BallMean.integrable r f)]
  apply integral_congr_ae
  refine ae_of_all _ fun a => ?_
  refine (test (translate a f) m d).trans ?_
  exact integral_congr_ae (ae_restrict_of_ae (WholeSpace.slide a f))

end Continuum.LocalPairing
