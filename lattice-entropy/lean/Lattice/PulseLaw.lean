module

public import Lattice.PulseBoundary

/-!
# The two sampling laws and the exit criterion with an explicit coefficient
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise ContDiff Lattice.Symbol
open Lattice.Crystal Lattice.Rescale Lattice.ConvexSample
open Lattice.CropBox (Grid)
open Lattice.CropDrift (avgError mean abs_integrable constants)
open Lattice.Cooling (occupation valid)
open Lattice.Atoms (region)
open Lattice.LevelChart (lift Coordinates)
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Continuum.GraphWindow (Smooth Patch)
open Continuum.GraphWeights (Partition)
open Lattice.SampleEstimate
open Lattice.EntropySampling (Observable)
open Lattice.CropRemainder (q m)
open Lattice.SlabResponse (Regular)
open Lattice.SampleRemainder (residual Sections)
open Continuum.Directions (Sphere)
open Continuum.Dilation (loss)
open Continuum.FirstVariation (variation)
open scoped ENNReal
open Lattice.SampleDirection (difference prediction variance)
open Lattice.Symbol (Occupation coeff hermitian)
open Lattice.FlowRelative (distance coeff_bound distance_nonneg)
open Lattice.CoolLimit (Match)
open Lattice.SampleRemainder (Warm)
open Lattice.CoolEndpoint (Endpoint)
open Continuum.GeometricExpansion (leading)
open Lattice.CoolVariance (profile Control atZero)
open Lattice.CoolRate (law)
open Continuum.Directions (width)
open Lattice.Atoms (vec)
open Lattice.SamplingFloor (error)
open Lattice.Symbol (filled)
open Lattice.ColdVariance (halfArea)
open Lattice.CoolSequence (defect)
open Lattice.PulseConstant (constant correction)
open Lattice.CoolLaw (Limits)
open Lattice.LevelCold (normals)
namespace Lattice.PulseLaw

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {bd : Bornology.IsBounded D}
    {L T a b c C B η δ β t₀ : ℝ} {Q R : Finset (Grid d) → ℝ} {P : Prop}
variable {g e : UnitAddTorus d → ℝ} {μ α : ℝ}
    {U : Finset (Patch (region D))} {f : ℝ → ℝ}
    {τ : Measure (Sphere (EuclideanSpace ℝ d))}
variable {s t : UnitAddTorus d → ℝ}
    {mg : Measurable g} {hα : 0 < α} {p n K : ℝ}
variable {x : Coordinates g}
variable {sizes temps : ℕ → ℝ} {origins : ℕ → (d → ℝ)}
  {obs : ℕ → Finset (Grid d) → ℝ}

/-- Excess over the variance, in normalized torus coordinates.  The
spatial and momentum normal measures entering the leading term are both
half measures.  The factor π² comes from the normalization of c_f. -/
def excess (x : Coordinates g) (τ : Measure (Sphere (EuclideanSpace ℝ d))) (α : ℝ) :=
  Real.pi^2 * (constant (entropy α)-weight α*constant LayerTransfer.variance) *
    leading (normals x.σ x.S) ((2:ℝ≥0∞)⁻¹ • τ)

theorem explicit [IsFiniteMeasure τ] (hg : ContDiff ℝ ∞ (lift g))
    (u : Limits mg hα bd P x τ b) : b = excess x τ α := by
  rw [excess,← PulseConstant.identity hα]
  exact tendsto_nhds_unique u.boundary (PulseBoundary.identify x hg hα)

variable [Nonempty d]

theorem smooth (mg : Measurable g) (hg : ContDiff ℝ ∞ (lift g)) (reg : Regular g 0)
    (hα : 0 < α) (x : Coordinates g) (A : Partition U) (op : IsOpen D)
    (bd : Bornology.IsBounded D) (ne : D.Nonempty) (sm : Smooth (region D)) :
    Limits mg hα bd (Sections D) x (Continuum.GraphArea.area A)
      (excess x (Continuum.GraphArea.area A) α) := by
  obtain ⟨b,u⟩ := CoolLaw.smooth mg hg reg hα x A op bd ne sm
  rwa [← explicit hg u]

theorem poly (mg : Measurable g) (hg : ContDiff ℝ ∞ (lift g)) (reg : Regular g 0)
    (hα : 0 < α) (x : Coordinates g) (A : CrossPoly.Cover (region D)) (op : IsOpen D)
    (bd : Bornology.IsBounded D) (ne : D.Nonempty)
    (ro : interior (closure (region D)) = region D) :
    Limits mg hα bd True x (CrossPoly.area A) (excess x (CrossPoly.area A) α) := by
  let _ := CrossPoly.area_finite A (Atoms.opened op) (Atoms.bounded bd)
  obtain ⟨b,u⟩ := CoolLaw.poly mg hg reg hα x A op bd ne ro
  rwa [← explicit hg u]

#print axioms smooth
#print axioms poly

end Lattice.PulseLaw
