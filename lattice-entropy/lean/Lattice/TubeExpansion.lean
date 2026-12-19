module

public import Lattice.VarianceArea
public import Continuum.ProjectedArea
public import Continuum.MomentLimit

/-!
# Shift-averaged area terms for smooth cuts

The smooth graph atlas gives the normal-width model on a spatial
cut without assuming that the cut is convex. The exact variance
pairing then yields the two geometric terms.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real UnitAddTorus
open scoped Pointwise RealInnerProductSpace
open Lattice.Crystal Lattice.Sampling Lattice.Symbol Lattice.Surface
open Lattice.Rescale Lattice.ConvexSample Continuum.Dilation
open Lattice.Atoms Lattice.VarianceArea Lattice.Wrapped Lattice.Momentum
open Continuum.Cosine Continuum.ScaleSpectrum Continuum.CosineLaw Continuum.SpectralBody
open Continuum.Directions Continuum.GeometricExpansion
namespace Lattice.TubeExpansion

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {S : Set (UnitAddTorus d)}

/-- A finite measure of normal directions and a quadratic cosine-deficit
model for every bounded open cut with a smooth graph boundary. -/
theorem smooth_model (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (region D)) :
    ∃ σ : Measure (Sphere (EuclideanSpace ℝ d)), IsFiniteMeasure σ ∧
      ∃ M : ℝ, Models (angular (region D)) σ M := by
  let W : Continuum.Band.Window (EuclideanSpace ℝ d) :=
    ⟨region D,(Atoms.opened op).measurableSet,Atoms.bounded bnd⟩
  obtain ⟨s,atlas⟩ := Continuum.GraphAtlas.atlas W.bounded smooth
  obtain ⟨a⟩ := Continuum.GraphWeights.exists_partition atlas
  obtain ⟨M,h⟩ := Continuum.ProjectedArea.models (D := W) a smooth
  exact ⟨Continuum.ProjectedArea.half a,inferInstance,M,h⟩

variable [Nonempty d]

/-- The exact shift-averaged variance has both geometric terms and a
power error for a smooth, possibly nonconvex cut. The momentum profile
may wrap around the torus. -/
theorem averaged_of_model (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (m : MeasurableSet S) {K M : ℝ} (h : Profile (atoms S) K)
    {σ τ : Measure (Sphere (EuclideanSpace ℝ d))} [IsFiniteMeasure σ] [IsFiniteMeasure τ]
    (model : Models (angular (region D)) σ M) (proj : Projection (periodic S) τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      |areaInv d L * Surface.average (filled S) (sites bnd L) -
        (leading τ σ * log L + coefficient D S σ τ)| ≤ C/L^(1/3:ℝ) := by
  let _ : IsFiniteMeasure (atoms S) := Atoms.finite (sea m)
  have f : volume (region D) < ⊤ := (size op.measurableSet).trans_lt bnd.measure_lt_top
  let _ := spectral (Atoms.opened op).measurableSet f
  have q : Projection (loss volume (region D)) σ := by
    have t := Continuum.TangentMeasure.represents model
    intro y
    have k := t y
    simp only [deficit_eq (Atoms.opened op).measurableSet f] at k
    exact k
  obtain ⟨C,c,w⟩ := coefficients (μ := atoms S)
    (loss_eq m) (deficit_eq (Atoms.opened op).measurableSet f) h
    (Continuum.MomentLimit.profile model) proj q
  refine ⟨C,c,fun L p => ?_⟩
  rw [average_eq op bnd (sea m) (zero_lt_one.trans_le p)]
  exact w L p

/-- The spatial profile and its normal weights need not be supplied.
They are constructed from the smooth boundary of the cut. -/
theorem smooth_averaged (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (region D)) (m : MeasurableSet S)
    {K : ℝ} (h : Profile (atoms S) K)
    (τ : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure τ]
    (proj : Projection (periodic S) τ) :
    ∃ σ : Measure (Sphere (EuclideanSpace ℝ d)), IsFiniteMeasure σ ∧
      (∃ M, Models (angular (region D)) σ M) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
        |areaInv d L * Surface.average (filled S) (sites bnd L) -
          (leading τ σ * log L + coefficient D S σ τ)| ≤ C/L^(1/3:ℝ) := by
  obtain ⟨σ,f,M,hM⟩ := smooth_model op bnd smooth
  let _ : IsFiniteMeasure σ := f
  exact ⟨σ,f,⟨M,hM⟩,averaged_of_model op bnd m h hM proj⟩

#print axioms smooth_model
#print axioms averaged_of_model
#print axioms smooth_averaged

end Lattice.TubeExpansion
