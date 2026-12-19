module

public import Lattice.WarmBoundaryArea

/-! Exact exchange of the Fourier displacement sum and the normal integral. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical BigOperators InnerProductSpace RealInnerProductSpace ENNReal
open Lattice.Atoms Lattice.ColdVariance
open Continuum.Directions Continuum.GraphWindow Continuum.GraphWeights
namespace Lattice.WarmBoundary

variable {d : Type*} [Fintype d] {w : (d → ℤ) → ℂ}

/-- A first moment of the mixed Fourier amplitudes permits passage
through the finite measure on boundary normals. -/
theorem integral_series (σ : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure σ]
    (hw : Summable (fun h => ‖w h‖*‖vec h‖)) :
    (∫ y, ∑' h : d → ℤ, term w h y ∂σ) =
      (∑' h : d → ℤ, w h * (width σ (vec h):ℂ)).re := by
  have hF (h : d → ℤ) := term_integrable (σ := σ) w h
  have hs : Summable (fun h => ∫ y, ‖term w h y‖ ∂σ) := by
    refine (hw.mul_left (σ.real univ)).of_nonneg_of_le
      (fun _ => integral_nonneg (fun _ => norm_nonneg _)) (fun h => ?_)
    have e := integral_mono (hF h).norm (integrable_const (‖w h‖*‖vec h‖)) (term_bound w h)
    simpa only [integral_const,smul_eq_mul] using e
  rw [← integral_tsum_of_summable_integral_norm hF hs]
  have eq (h : d → ℤ) : (∫ y, term w h y ∂σ) =
      (w h * (width σ (vec h):ℂ)).re := by
    unfold term width
    rw [integral_mul_const,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    ring
  simp only [eq]
  have h := ((weighted_width_summable σ hw).hasSum.mapL Complex.reCLM)
  exact h.tsum_eq

variable {D : Set (d → ℝ)} {S : Finset (Patch (region D))}

/-- The factor one-half becomes the half-area normal measure in the
width coefficient. -/
theorem normalSeries_integral (A : Partition S)
    (hw : Summable (fun h => ‖w h‖*‖vec h‖)) :
    (∫ y, normalSeries w y ∂Continuum.GraphArea.area A) =
      (∑' h : d → ℤ, w h * (width (halfArea A) (vec h):ℂ)).re := by
  calc
    _ = (1/2:ℝ) * ∫ y, ∑' h : d → ℤ, term w h y ∂Continuum.GraphArea.area A :=
      integral_const_mul _ _
    _ = ∫ y, ∑' h : d → ℤ, term w h y ∂halfArea A := by
      rw [halfArea,integral_smul_measure]
      norm_num [ENNReal.toReal_inv,smul_eq_mul]
    _ = _ := integral_series (halfArea A) hw

#print axioms normalSeries_integral

end Lattice.WarmBoundary
