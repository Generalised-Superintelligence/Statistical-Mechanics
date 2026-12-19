module

public import Lattice.CrossDifferenceCancellation
public import Lattice.CrossKernel
public import Lattice.CrossPsi

/-!
# Exact finite-temperature crossover difference

The logarithmic change of the normal-width contribution is isolated
from the regularized spatial translation loss.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Topology Filter Real
open scoped Classical RealInnerProductSpace
open Continuum.Directions Continuum.Cosine Continuum.SinhWindow Continuum.ThermalKernel
open Continuum.Dilation Continuum.SpectralBody Continuum.FirstVariation
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Lattice.Atoms
namespace Lattice.CrossDifference

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {X : Type*} [MeasurableSpace X] (σ : Measure X) [IsFiniteMeasure σ] (s : Surface X E)
variable {ν : Measure E} {τ : Measure (Sphere E)} [IsFiniteMeasure ν] [IsFiniteMeasure τ]
variable {M K r b : ℝ}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem deficit_range (ν : Measure E) [IsFiniteMeasure ν] (x : E) :
    deficit ν x ∈ Icc 0 (2*ν.real univ) := by
  refine ⟨?_,(le_abs_self _).trans (cap ν x)⟩
  exact integral_nonneg (fun _ => sub_nonneg.mpr (Real.cos_le_one _))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem kernel_difference (hr : 0 < r) (hb : 0 < b) (u : X) :
    (∫ t : ℝ, (kernel (rate s r u) t - kernel (rate s b u) t) * |t|) =
      2*Real.log (b/r) := by
  rw [CrossKernel.integral_difference (rate_pos s hr u) (rate_pos s hb u),
    rate_ratio s r b hr u]

theorem difference (model : Models ν τ M) (hr : 0 < r) (hb : 0 < b)
    (hK : ∀ u, (s.speed u)⁻¹ ≤ K) :
    adjustment σ s (deficit ν) (width τ) r -
      adjustment σ s (deficit ν) (width τ) b =
      (2/π * ∫ u, width τ (s.normal u) ∂σ)*Real.log (r/b) -
        (CrossPsi.psi σ s (deficit ν) r - CrossPsi.psi σ s (deficit ν) b) := by
  obtain ⟨iAr,jAr⟩ := adjustment_integrable σ s model hr
  obtain ⟨iAb,jAb⟩ := adjustment_integrable σ s model hb
  have md := (Continuum.Cosine.limit ν).measurable
  have dm : 0 ≤ 2*ν.real univ := by positivity
  have dr := deficit_range ν
  have iPr (u : X) : Integrable (regularized s (deficit ν) r u) :=
    CrossPsi.integrable_inner s (deficit ν) md dr dm hr u
  have iPb (u : X) : Integrable (regularized s (deficit ν) b u) :=
    CrossPsi.integrable_inner s (deficit ν) md dr dm hb u
  have jPr : Integrable (fun u => π⁻¹ * ∫ t, regularized s (deficit ν) r u t) σ :=
    CrossPsi.integrable_outer σ s (deficit ν) md dr dm hr hK
  have jPb : Integrable (fun u => π⁻¹ * ∫ t, regularized s (deficit ν) b u t) σ :=
    CrossPsi.integrable_outer σ s (deficit ν) md dr dm hb hK
  exact mean_cancel σ s (deficit ν) r b hr hb iAr iAb iPr iPb jAr jAb jPr jPb
    (kernel_difference s hr hb)

/-- The same exact identity for the translation loss and directional
variation of an arbitrary smooth bounded open spatial sample. -/
theorem spatial_difference {d : Type*} [Fintype d] {D : Set (d → ℝ)}
    {P : Finset (Patch (region D))} (A : Partition P)
    (σ : Measure X) [IsFiniteMeasure σ] (s : Surface X (EuclideanSpace ℝ d))
    (op : IsOpen D) (bnd : Bornology.IsBounded D) (smooth : Smooth (region D))
    (hr : 0 < r) (hb : 0 < b) (hK : ∀ u, (s.speed u)⁻¹ ≤ K) :
    adjustment σ s (loss volume (region D)) (variation volume (region D)) r -
      adjustment σ s (loss volume (region D)) (variation volume (region D)) b =
      (2/π * ∫ u, variation volume (region D) (s.normal u) ∂σ)*Real.log (r/b) -
        (CrossPsi.psi σ s (loss volume (region D)) r -
          CrossPsi.psi σ s (loss volume (region D)) b) := by
  obtain ⟨M,model⟩ := ColdVariance.chosen_model A op bnd smooth
  have f : volume (region D) < ⊤ := (Atoms.size op.measurableSet).trans_lt bnd.measure_lt_top
  let _ := spectral (Atoms.opened op).measurableSet f
  have w := CrossVariance.normals_of_model op bnd model
  have h := difference σ s model hr hb hK
  rw [funext (deficit_eq (Atoms.opened op).measurableSet f),← funext w] at h
  exact h

end Lattice.CrossDifference
