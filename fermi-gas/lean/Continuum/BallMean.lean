module

public import Continuum.BandSupport
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Averages of translations in Hilbert space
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
namespace Continuum.BallMean

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {f g : Full E} {a : E} {U V : Set E}

variable {r M : ℝ}

def mass (E : Type*) [NormedAddCommGroup E] [MeasureSpace E] (r : ℝ) :=
  volume.real (ball (0 : E) r)

def smooth (r : ℝ) (f : Full E) : Full E :=
  (mass E r)⁻¹ • ∫ a in ball (0 : E) r, translate a f

theorem positive (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (p : 0 < r) :
    0 < mass E r :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) p).ne' measure_ball_lt_top.ne

theorem continuous (f : Full E) : Continuous fun a => translate a f := by
  let t : E → C(E,E) := fun a => ⟨fun x => x+a,continuous_id.add continuous_const⟩
  have c : Continuous t := ContinuousMap.continuous_of_continuous_uncurry t
    (continuous_snd.add continuous_fst)
  exact (continuous_const (y := f)).compMeasurePreservingLp c
    (fun a => measurePreserving_add_right volume a) (by norm_num)

theorem integrable (r : ℝ) (f : Full E) :
    IntegrableOn (fun a => translate a f) (ball (0 : E) r) :=
  ((continuous f).continuousOn.integrableOn_compact (isCompact_closedBall _ r)).mono_set
    ball_subset_closedBall

theorem spectrum (u : MeasurableSet U) (h : InBand U f) (r : ℝ) :
    InBand U (smooth r f) := by
  have e : band U (smooth r f) = smooth r f := by
    rw [smooth,map_smul_of_tower,← integral_comp_comm _ (integrable r f)]
    simp_rw [fun a => BandSupport.fixed u (BandSupport.translation h a)]
  exact e ▸ BandSupport.projection u (smooth r f)

theorem error (p : 0 < r) (h : ∀ a ∈ ball (0 : E) r, ‖translate a f - f‖ ≤ M) :
    ‖smooth r f - f‖ ≤ M := by
  have b := positive E p
  have e : smooth r f - f =
      (mass E r)⁻¹ • ∫ a in ball (0 : E) r, translate a f - f := by
    rw [integral_sub (integrable r f) (integrableOn_const measure_ball_lt_top.ne),
      setIntegral_const,smul_sub]
    exact congrArg (smooth r f - ·) (inv_smul_smul₀ b.ne' f).symm
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr b)]
  exact (inv_mul_le_iff₀ b).mpr (by rw [mul_comm]; exact
    norm_setIntegral_le_of_norm_le_const measure_ball_lt_top h)

theorem identity (f : Full E) : translate 0 f = f := by
  apply Lp.ext
  simpa using WholeSpace.slide 0 f

theorem limit (f : Full E) : Tendsto (fun r => smooth r f) (𝓝[>] 0) (𝓝 f) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  obtain ⟨δ,d,b⟩ := Metric.continuousAt_iff.mp ((continuous f).continuousAt (x := 0)) (ε/2)
    (half_pos hp)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds d)] with r a l
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (error a fun x hx => ?_) (half_lt_self hp)
  have w := b (lt_trans (mem_ball.mp hx) l)
  rw [identity,dist_eq_norm] at w
  exact w.le

end Continuum.BallMean
