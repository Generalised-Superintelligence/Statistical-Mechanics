module

public import Lattice.EdgeSampling

/-!
# Theorem 1 for both observables and the main exit criterion of Theorem 2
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
open Lattice.EdgeFormula (cold)
open Lattice.PulseLaw (excess)
open Lattice.EdgeSampling (Estimate)
open Lattice.SamplingPoly (FlatBoundary)
namespace Lattice.EdgeLaw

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

/-- The same geometry works for all temperature caps, all Rényi orders,
both definitions of the observable and all sequences of shifts. -/
structure Laws (mg : Measurable g) (bd : Bornology.IsBounded D) (P : Prop)
    (x : Coordinates g) (τ : Measure (Sphere (EuclideanSpace ℝ d))) : Prop where
  number : ∀ t₀, 0 < t₀ → Estimate bd P x τ t₀ LayerTransfer.variance
    (fun T => EdgeOscillation.Observable (valid mg 0 T))
  entropy : ∀ {α : ℝ}, ∀ hα : 0 < α, ∀ t₀, 0 < t₀ → Estimate bd P x τ t₀ (entropy α)
    (fun T => Observable (valid mg 0 T) hα)
  criterion : ∀ {α : ℝ}, ∀ hα : 0 < α, CoolLaw.Limits mg hα bd P x τ (excess x τ α)

variable [Nonempty d]

theorem smooth (mg : Measurable g) (hg : ContDiff ℝ ∞ (lift g)) (reg : Regular g 0)
    (x : Coordinates g) (A : Partition U) (op : IsOpen D)
    (bd : Bornology.IsBounded D) (ne : D.Nonempty) (sm : Smooth (region D)) :
    Laws mg bd (Sections D) x (Continuum.GraphArea.area A) := by
  have t {α : ℝ} (p : 0 < α) := PulseLaw.smooth mg hg reg p x A op bd ne sm
  exact ⟨fun _ z => EdgeSampling.variance_estimate mg (CropGeometry.smooth op bd sm) z
    (SampleVariance.smooth x A op bd ne sm) (CoolVariance.smooth x A op bd ne sm _),
    fun p _ z => EdgeSampling.entropy_estimate z (t p),t⟩

theorem poly (mg : Measurable g) (hg : ContDiff ℝ ∞ (lift g)) (reg : Regular g 0)
    (x : Coordinates g) (A : CrossPoly.Cover (region D)) (op : IsOpen D)
    (bd : Bornology.IsBounded D) (ne : D.Nonempty)
    (ro : interior (closure (region D)) = region D) :
    Laws mg bd True x (CrossPoly.area A) := by
  let _ := CrossPoly.area_finite A (Atoms.opened op) (Atoms.bounded bd)
  have t {α : ℝ} (p : 0 < α) := PulseLaw.poly mg hg reg p x A op bd ne ro
  exact ⟨fun _ z => EdgeSampling.variance_estimate mg (CropGeometry.poly op bd A ro).1 z
    (SampleVariance.poly x A op bd ne ro) (CoolVariance.poly x A op bd ne ro _),
    fun p _ z => EdgeSampling.entropy_estimate z (t p),t⟩

def Conclusion (mg : Measurable g) (x : Coordinates g) :=
  ∀ {D : Set (d → ℝ)}, IsOpen D → ∀ bd : Bornology.IsBounded D, D.Nonempty →
    (Smooth (region D) → ∃ (U : Finset (Patch (region D))) (A : Partition U),
      Laws mg bd (Sections D) x (Continuum.GraphArea.area A)) ∧
    (FlatBoundary (region D) → interior (closure (region D)) = region D →
      ∃ A : CrossPoly.Cover (region D), Laws mg bd True x (CrossPoly.area A))

theorem regular_dispersion (hg : ContDiff ℝ ∞ (lift g)) (reg : Regular g 0) :
    ∃ x : Coordinates g, Conclusion (WarmMoment.measurable_of_smooth hg) x := by
  obtain ⟨x⟩ := LevelChart.exists_coordinates hg reg
  refine ⟨x,fun {D} op bd ne => ⟨?_,?_⟩⟩
  · intro sm
    obtain ⟨U,c⟩ := Continuum.GraphAtlas.atlas (Atoms.bounded bd) sm
    obtain ⟨A⟩ := Continuum.GraphWeights.exists_partition c
    exact ⟨U,A,smooth _ hg reg x A op bd ne sm⟩
  · intro flat ro
    obtain ⟨A⟩ := CrossPoly.exists_cover flat
    exact ⟨A,poly _ hg reg x A op bd ne ro⟩

/-- Shift the energy origin to the given chemical potential. The regular
level supplies the chart and the window supplies the normal measure. -/
theorem theorem_one (he : ContDiff ℝ ∞ (lift e)) (reg : Regular e μ) :
    ∃ x : Coordinates (fun z => e z-μ),
      Conclusion (WarmMoment.measurable_of_smooth (SlabResponse.shift he reg).1) x :=
  regular_dispersion (SlabResponse.shift he reg).1 (SlabResponse.shift he reg).2

#print axioms theorem_one

end Lattice.EdgeLaw
