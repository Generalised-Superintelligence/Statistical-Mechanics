module

public import Lattice.CrossDifferenceAlgebra

/-!
# Integrating the line cancellation
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Topology Filter Real
open scoped Classical RealInnerProductSpace
open Continuum.Directions Continuum.Cosine Continuum.SinhWindow Continuum.ThermalKernel
namespace Lattice.CrossDifference

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {X : Type*} [MeasurableSpace X] (σ : Measure X) [IsFiniteMeasure σ] (s : Surface X E)
variable {τ : Measure (Sphere E)} [IsFiniteMeasure τ]

def regularizedMean (σ : Measure X) (s : Surface X E) (D : E → ℝ) (r : ℝ) : ℝ :=
  ∫ u, π⁻¹*∫ t : ℝ, regularized s D r u t ∂volume ∂σ

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasure σ] [IsFiniteMeasure τ] in
theorem mean_cancel (D : E → ℝ) (r b : ℝ) (hr : 0 < r) (hb : 0 < b)
    (iAr : ∀ u, Integrable (slice s D (width τ) r u))
    (iAb : ∀ u, Integrable (slice s D (width τ) b u))
    (iPr : ∀ u, Integrable (regularized s D r u))
    (iPb : ∀ u, Integrable (regularized s D b u))
    (jAr : Integrable (fun u => π⁻¹*∫ t, slice s D (width τ) r u t) σ)
    (jAb : Integrable (fun u => π⁻¹*∫ t, slice s D (width τ) b u t) σ)
    (jPr : Integrable (fun u => π⁻¹*∫ t, regularized s D r u t) σ)
    (jPb : Integrable (fun u => π⁻¹*∫ t, regularized s D b u t) σ)
    (hK : ∀ u, (∫ t : ℝ, (kernel (rate s r u) t - kernel (rate s b u) t) * |t|) =
      2*Real.log (b/r)) :
    adjustment σ s D (width τ) r - adjustment σ s D (width τ) b =
      (2/π * ∫ u, width τ (s.normal u) ∂σ)*Real.log (r/b) -
        (regularizedMean σ s D r - regularizedMean σ s D b) := by
  let A := fun (r : ℝ) (u : X) => π⁻¹*∫ t, slice s D (width τ) r u t
  let P := fun (r : ℝ) (u : X) => π⁻¹*∫ t, regularized s D r u t
  have pointwise (u : X) :
      (A r u - A b u) + (P r u - P b u) =
        (2/π*Real.log (r/b))*width τ (s.normal u) := by
    have h := line_cancel (τ := τ) s D r b u (iAr u) (iAb u) (iPr u) (iPb u)
    rw [hK u,Real.log_div hb.ne' hr.ne'] at h
    unfold A P
    calc
      _ = π⁻¹*(((∫ t, slice s D (width τ) r u t) - ∫ t, slice s D (width τ) b u t) +
        ((∫ t, regularized s D r u t) - ∫ t, regularized s D b u t)) := by ring
      _ = _ := by rw [h,Real.log_div hr.ne' hb.ne']; ring
  have eq : ((∫ u, A r u ∂σ) - ∫ u, A b u ∂σ) +
      ((∫ u, P r u ∂σ) - ∫ u, P b u ∂σ) =
        (2/π * ∫ u, width τ (s.normal u) ∂σ)*Real.log (r/b) := by
    have ia : Integrable (fun u => A r u - A b u) σ := jAr.sub jAb
    have ip : Integrable (fun u => P r u - P b u) σ := jPr.sub jPb
    rw [← integral_sub (show Integrable (A r) σ from jAr) (show Integrable (A b) σ from jAb),
      ← integral_sub (show Integrable (P r) σ from jPr) (show Integrable (P b) σ from jPb),
      ← integral_add ia ip]
    calc
      _ = ∫ u, (2/π*Real.log (r/b))*width τ (s.normal u) ∂σ :=
        integral_congr_ae (ae_of_all _ pointwise)
      _ = _ := by rw [integral_const_mul]; ring
  change ((∫ u, A r u ∂σ) - ∫ u, A b u ∂σ) = _ - ((∫ u, P r u ∂σ) - ∫ u, P b u ∂σ)
  linarith only [eq]

end Lattice.CrossDifference
