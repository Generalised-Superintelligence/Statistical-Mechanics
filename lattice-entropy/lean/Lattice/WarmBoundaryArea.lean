module

public import Lattice.ColdVariance
public import Lattice.ColdMeanWeight

/-! Summability and integration of mixed Fourier amplitudes against
the boundary normal measure. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology UnitAddTorus
open scoped Classical RealInnerProductSpace InnerProductSpace BigOperators
open Lattice.Atoms Lattice.Symbol Lattice.ColdVariance
open Continuum.Directions Continuum.GraphWindow Continuum.GraphWeights
namespace Lattice.WarmBoundary

variable {d : Type*} [Fintype d]

def FirstMoment (g : UnitAddTorus d → ℝ) : Prop :=
  Summable (fun h : d → ℤ => (1+‖vec h‖)*‖coeff g h‖)

theorem absolute {g : UnitAddTorus d → ℝ} (h : FirstMoment g) :
    Summable (fun k => ‖coeff g k‖) :=
  ColdMean.summable_coeff_norm (fun _ => norm_nonneg _) h

theorem first_squared {g : UnitAddTorus d → ℝ} (h : FirstMoment g) :
    Summable (fun k : d → ℤ => ‖vec k‖ * ‖coeff g k‖^2) := by
  let C := ∑' k, ‖coeff g k‖
  have b (k : d → ℤ) : ‖coeff g k‖ ≤ C :=
    (absolute h).le_tsum k (fun _ _ => norm_nonneg _)
  refine (h.mul_right C).of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
  have cc : 0 ≤ C := tsum_nonneg (fun _ => norm_nonneg _)
  calc
    _ = (‖vec k‖*‖coeff g k‖)*‖coeff g k‖ := by ring
    _ ≤ (‖vec k‖*‖coeff g k‖)*C := mul_le_mul_of_nonneg_left (b k) (by positivity)
    _ ≤ (1+‖vec k‖)*‖coeff g k‖*C :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) cc

theorem mixed_moment {g f : UnitAddTorus d → ℝ} (hg : FirstMoment g) (hf : FirstMoment f) :
    Summable (fun k : d → ℤ => ‖coeff g k * coeff f (-k)‖ * ‖vec k‖) := by
  let C := ∑' k, ‖coeff f k‖
  have b (k : d → ℤ) : ‖coeff f (-k)‖ ≤ C :=
    (absolute hf).le_tsum (-k) (fun _ _ => norm_nonneg _)
  have cc : 0 ≤ C := tsum_nonneg (fun _ => norm_nonneg _)
  refine (hg.mul_right C).of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
  rw [norm_mul,show ‖coeff g k‖*‖coeff f (-k)‖*‖vec k‖ =
    ‖vec k‖*‖coeff g k‖*‖coeff f (-k)‖ by ring]
  calc
    _ ≤ ‖vec k‖*‖coeff g k‖*C := mul_le_mul_of_nonneg_left (b k) (by positivity)
    _ ≤ (1+‖vec k‖)*‖coeff g k‖*C :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) cc

variable {σ : Measure (Sphere (EuclideanSpace ℝ d))} [IsFiniteMeasure σ]

theorem width_nonneg (σ : Measure (Sphere (EuclideanSpace ℝ d))) (x : EuclideanSpace ℝ d) :
    0 ≤ width σ x := integral_nonneg (fun _ => abs_nonneg _)

theorem width_le (σ : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure σ]
    (x : EuclideanSpace ℝ d) :
    width σ x ≤ σ.real univ * ‖x‖ := by
  have e := integral_mono (finite_width σ x) (integrable_const ‖x‖) (fun y => projection y x)
  simpa only [width,integral_const,smul_eq_mul] using e

def term (w : (d → ℤ) → ℂ) (h : d → ℤ) (y : Sphere (EuclideanSpace ℝ d)) : ℝ :=
  |⟪(y : EuclideanSpace ℝ d),vec h⟫_ℝ| * (w h).re

theorem term_bound (w : (d → ℤ) → ℂ) (h : d → ℤ) (y : Sphere (EuclideanSpace ℝ d)) :
    ‖term w h y‖ ≤ ‖w h‖ * ‖vec h‖ := by
  rw [term,Real.norm_eq_abs,abs_mul,abs_abs,mul_comm]
  exact mul_le_mul (Complex.abs_re_le_norm _) (projection y _) (abs_nonneg _) (norm_nonneg _)

theorem term_integrable (w : (d → ℤ) → ℂ) (h : d → ℤ) :
    Integrable (term w h) σ := by
  unfold term
  exact (finite_width σ (vec h)).mul_const _

def normalSeries (w : (d → ℤ) → ℂ) (y : Sphere (EuclideanSpace ℝ d)) : ℝ :=
  (1/2) * ∑' h : d → ℤ, term w h y

theorem normalSeries_continuous {w : (d → ℤ) → ℂ}
    (hw : Summable (fun h => ‖w h‖*‖vec h‖)) : Continuous (normalSeries w) := by
  apply continuous_const.mul
  apply continuous_tsum (u := fun h => ‖w h‖*‖vec h‖) (f := fun h => term w h)
  · intro h
    unfold term
    fun_prop
  · exact hw
  · exact term_bound w

theorem normalSeries_integrable {w : (d → ℤ) → ℂ}
    (hw : Summable (fun h => ‖w h‖*‖vec h‖)) :
    Integrable (normalSeries w) σ :=
  (normalSeries_continuous hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem weighted_width_summable (σ : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure σ]
    {w : (d → ℤ) → ℂ} (hw : Summable (fun h => ‖w h‖*‖vec h‖)) :
    Summable (fun h => w h * (width σ (vec h):ℂ)) := by
  refine (hw.mul_left (σ.real univ)).of_norm_bounded (fun h => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (width_nonneg σ _)]
  exact (mul_le_mul_of_nonneg_left (width_le σ _) (norm_nonneg _)).trans_eq (by ring)

#print axioms mixed_moment
#print axioms normalSeries_integrable

end Lattice.WarmBoundary
