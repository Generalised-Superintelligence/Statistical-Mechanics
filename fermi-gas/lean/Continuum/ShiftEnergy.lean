module

public import Continuum.BallCharacter

/-!
# Averaged translation cost controls the Fourier tail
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
namespace Continuum.ShiftEnergy

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {f g : Full E} {a : E} {U V : Set E}

variable {r M : ℝ}

def density (f : Full E) (t : ℝ) (ξ a : E) :=
  ‖symbol t ξ a-1‖^2 * ‖(𝓕 f : Full E) ξ‖^2

theorem nonneg (f : Full E) (t : ℝ) (ξ a : E) : 0 ≤ density f t ξ a := by
  unfold density
  positivity

theorem integrable (f : Full E) (t : ℝ) :
    Integrable (Function.uncurry (density f t))
      (volume.prod (volume.restrict (ball (0:E) 1))) := by
  have : IsFiniteMeasure (volume.restrict (ball (0:E) 1)) :=
    ⟨by simpa using (measure_ball_lt_top (μ := volume) (x := (0:E)) (r := 1))⟩
  have i := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
    (Lp.memLp (𝓕 f : Full E))
  have c : Continuous fun p : E × E => ‖symbol t p.1 p.2-1‖^2 := by
    unfold symbol phase angular
    fun_prop
  refine ((i.const_mul 4).comp_fst (volume.restrict (ball (0:E) 1))).mono' (c.measurable.mul
    (((Lp.stronglyMeasurable (𝓕 f : Full E)).measurable.comp measurable_fst).norm.pow_const 2)
    |>.aestronglyMeasurable) ?_
  refine ae_of_all _ fun ⟨ξ,a⟩ => ?_
  change ‖density f t ξ a‖ ≤ 4*‖(𝓕 f : Full E) ξ‖^2
  rw [Real.norm_of_nonneg (nonneg _ _ _ _),density]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h := norm_sub_le (symbol t ξ a) 1
  rw [BallCharacter.unit,norm_one] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by norm_num)

theorem energy (f : Full E) (t : ℝ) (a : E) :
    (∫ ξ, density f t ξ a) = ‖translate (t • a) f - f‖^2 := by
  rw [← Lp.norm_fourier_eq,fourier_sub,FourierMotion.translation,← HilbertRows.square]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (modulate (t • a) (𝓕 f)) (𝓕 f),
    WholeSpace.acts (t • a) (𝓕 f)] with x h k
  rw [density,h,Pi.sub_apply,k,← sub_one_mul,norm_mul,mul_pow]
  rfl

theorem tail (f : Full E) {t : ℝ} (d : MeasurableSet U)
    (b : ∀ ξ ∈ U, mass E 1 ≤ ∫ a in ball (0:E) 1, ‖symbol t ξ a - 1‖^2) :
    mass E 1 * ‖band U f‖^2 ≤
      ∫ a in ball (0:E) 1, ‖translate (t • a) f - f‖^2 := by
  have g := integrable f t
  have l := g.integral_prod_left
  have w : 0 ≤ᵐ[volume] fun ξ => ∫ a in ball (0:E) 1, density f t ξ a :=
    ae_of_all _ fun ξ => integral_nonneg (nonneg _ _ _)
  rw [FrequencyCut.energy d,← integral_const_mul]
  simp_rw [← energy]
  rw [← integral_integral_swap g]
  refine le_trans ?_ (integral_mono_measure (Measure.restrict_le_self (s := U)) w l)
  refine integral_mono_of_nonneg (ae_of_all _ fun ξ =>
    mul_nonneg (BallMean.positive E zero_lt_one).le (sq_nonneg _)) l.restrict ?_
  filter_upwards [ae_restrict_mem d] with ξ h
  change _ ≤ ∫ a in ball (0:E) 1, density f t ξ a
  simp only [density,integral_mul_const]
  exact mul_le_mul_of_nonneg_right (b ξ h) (sq_nonneg _)

end Continuum.ShiftEnergy
