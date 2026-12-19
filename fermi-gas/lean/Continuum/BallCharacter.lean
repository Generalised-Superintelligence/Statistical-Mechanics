module

public import Continuum.FlatPhase
public import Continuum.Rates
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Oscillation of a high-frequency character on a ball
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
open Continuum.Rates (Scale Poly Rapid)
namespace Continuum.BallCharacter

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {f g : Full E} {a : E} {U V : Set E}

variable {r M : ℝ}

def symbol (t : ℝ) (ξ a : E) := phase (angular (t • a)) ξ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous (t : ℝ) (ξ : E) : Continuous (symbol t ξ) := by
  unfold symbol phase angular
  fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem unit (t : ℝ) (ξ a : E) : ‖symbol t ξ a‖ = 1 :=
  FourierRows.phase_norm _ _

theorem integrable (t : ℝ) (ξ : E) :
    IntegrableOn (symbol t ξ) (ball (0:E) 1) :=
  ((continuous t ξ).continuousOn.integrableOn_compact (isCompact_closedBall _ 1)).mono_set
    ball_subset_closedBall

theorem transform (t : ℝ) (ξ : E) :
    (∫ a in ball (0:E) 1, symbol t ξ a) =
      𝓕 (mark (ball (0:E) 1)) (-(t • ξ)) := by
  rw [← integral_indicator measurableSet_ball, Real.fourier_eq']
  apply integral_congr_ae
  refine ae_of_all _ fun a => ?_
  dsimp only
  unfold symbol mark
  by_cases u : a ∈ ball (0:E) 1
  · rw [indicator_of_mem u,indicator_of_mem u,WholeSpace.character,inner_neg_right,
      real_inner_smul_right,real_inner_smul_right,real_inner_comm ξ,
      smul_eq_mul,mul_one]
    congr 3
    ring
  rw [indicator_of_notMem u,indicator_of_notMem u,smul_zero]

theorem decay (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (ξ : E), C < t*‖ξ‖ →
      ‖∫ a in ball (0:E) 1, symbol t ξ a‖ < mass E 1 / 2 := by
  have h : Tendsto (𝓕 (mark (ball (0:E) 1))) (cocompact E) (𝓝 0) :=
    tendsto_integral_exp_inner_smul_cocompact _
  obtain ⟨R,d⟩ := (Metric.mem_cocompact_iff_closedBall_compl_subset (0:E)).mp
    (Metric.tendsto_nhds.mp h _ (half_pos (BallMean.positive E zero_lt_one)))
  refine ⟨max R 1,lt_max_of_lt_right zero_lt_one,?_⟩
  intro t ξ v
  rw [transform,← dist_zero_right]
  apply d
  rw [mem_compl_iff,mem_closedBall,dist_zero_right,norm_neg,norm_smul,Real.norm_eq_abs]
  exact not_le.mpr (((le_max_left _ _).trans_lt v).trans_le
    (mul_le_mul_of_nonneg_right (le_abs_self t) (norm_nonneg _)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem identity (t : ℝ) (ξ a : E) :
    ‖symbol t ξ a-1‖^2 = 2 - 2*(symbol t ξ a).re := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_one,map_one,mul_one,
    Complex.normSq_eq_norm_sq,unit]
  ring

theorem lower (t : ℝ) (ξ : E)
    (h : ‖∫ a in ball (0:E) 1, symbol t ξ a‖ < mass E 1 / 2) :
    mass E 1 ≤ ∫ a in ball (0:E) 1, ‖symbol t ξ a-1‖^2 := by
  have k := (integrable t ξ)
  simp_rw [identity]
  have j : IntegrableOn (fun a => (symbol t ξ a).re) (ball (0:E) 1) := k.re
  rw [integral_sub (integrableOn_const measure_ball_lt_top.ne) (j.const_mul 2),
    integral_const_mul,setIntegral_const,smul_eq_mul]
  have a : (∫ a in ball (0:E) 1, (symbol t ξ a).re) =
    (∫ a in ball (0:E) 1, symbol t ξ a).re := integral_re k
  rw [a]
  have s := (Complex.re_le_norm _).trans h.le
  unfold mass at *
  linarith

end Continuum.BallCharacter
