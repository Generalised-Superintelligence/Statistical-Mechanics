module

public import Continuum.ShiftEnergy

/-!
# One translation controls both smoothing and frequency truncation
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
open Continuum.BallCharacter (symbol)
namespace Continuum.Modulus

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {f g : Full E} {a : E} {U V : Set E}

variable {r M : ℝ}

theorem maximum (f : Full E) (p : 0 ≤ r) :
    ∃ a : E, ‖a‖ ≤ r ∧ ∀ x : E, ‖x‖ ≤ r → ‖translate x f - f‖ ≤ ‖translate a f - f‖ := by
  obtain ⟨a,b,c⟩ := (isCompact_closedBall (0:E) r).exists_isMaxOn
    (nonempty_closedBall.mpr p) ((BallMean.continuous f).sub continuous_const |>.norm).continuousOn
  exact ⟨a,by simpa using b,fun x h => c (by simpa using h : x ∈ closedBall (0:E) r)⟩

theorem high (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Full E) (R : ℝ), 0 < R →
      ∃ a : E, ‖a‖ ≤ C*R⁻¹ ∧
        ‖band (closedBall (0:E) R)ᶜ f‖ ≤ ‖translate a f - f‖ := by
  obtain ⟨C,d,v⟩ := BallCharacter.decay E
  refine ⟨C,d,?_⟩
  intro f R h
  let t := C*R⁻¹
  have t₀ : 0 < t := by unfold t; positivity
  obtain ⟨a,e,l⟩ := maximum f t₀.le
  refine ⟨a,e,?_⟩
  have w (ξ : E) (u : ξ ∈ (closedBall (0:E) R)ᶜ) : C < t*‖ξ‖ := by
    rw [mem_compl_iff,mem_closedBall,dist_zero_right,not_le] at u
    exact (show C = t*R by unfold t; field_simp) ▸
      (show t*R < t*‖ξ‖ from mul_lt_mul_of_pos_left u t₀)
  have g := ShiftEnergy.tail f (measurableSet_closedBall.compl)
    (fun ξ u => BallCharacter.lower t ξ (v _ _ (w ξ u)))
  have j : (∫ x in ball (0:E) 1, ‖translate (t • x) f - f‖^2) ≤
      mass E 1 * ‖translate a f - f‖^2 := by
    refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun x =>
      sq_nonneg ‖translate (t • x) f - f‖) (integrableOn_const measure_ball_lt_top.ne
        (C := ‖translate a f-f‖^2)) ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x b
      refine pow_le_pow_left₀ (norm_nonneg _) (l _ ?_) 2
      rw [norm_smul,Real.norm_of_nonneg t₀.le]
      exact mul_le_of_le_one_right t₀.le (by simpa using (mem_ball.mp b).le)
    · rw [setIntegral_const,smul_eq_mul]
      exact le_rfl
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (le_of_mul_le_mul_left (g.trans j) (BallMean.positive E zero_lt_one))

theorem low (f : Full E) (h : 0 < r) :
    ∃ a : E, ‖a‖ ≤ r ∧ ‖smooth r f - f‖ ≤ ‖translate a f - f‖ := by
  obtain ⟨a,e,l⟩ := maximum f h.le
  exact ⟨a,e,BallMean.error h fun x b => l x (by simpa using (mem_ball.mp b).le)⟩

theorem volume (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h : 0 < r) :
    mass E r = r^(Module.finrank ℝ E) * mass E 1 := by
  unfold mass
  rw [measureReal_def,Measure.addHaar_ball_of_pos _ _ h,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),measureReal_def]

end Continuum.Modulus
