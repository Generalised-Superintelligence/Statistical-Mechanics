module

public import Lattice.RootCost
public import Lattice.RotationLaw

/-!
# The exit criterion, conditional increments and exceptional rotations
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff
open Lattice.Crystal Lattice.ConvexSample Lattice.Rescale
open Lattice.CropBox (Grid)
open Lattice.Atoms (region)
open Lattice.LevelChart (lift Coordinates)
open Continuum.GraphWindow (Smooth Patch)
open Continuum.GraphWeights (Partition)
open Lattice.SampleRemainder (Sections)
open Lattice.SamplingPoly (FlatBoundary)
open Lattice.RootLayer (Layer)
open Lattice.RotationGroup
open Lattice.RotationCut (Space rotate)
open Lattice.TangentLaw (Agreement Avoids)
namespace Lattice.CrystalLaw

variable {d : Type*} [Fintype d]
    {D : Set (d → ℝ)} {bd : Bornology.IsBounded D}
    {g e : UnitAddTorus d → ℝ} {μ : ℝ}
    {mg : Measurable g} {x : Coordinates g}

/-- In the polyhedral case the sampling estimates are uniform in the shift,
so both defects converge to zero even on resonant faces. -/
theorem polyhedral (A : CrossPoly.Cover (region D))
    (law : EdgeLaw.Laws mg bd True x (CrossPoly.area A)) :
    Agreement mg bd x (CrossPoly.area A) := by
  intro L T θ α hα Q large pos cool shift o
  have li := law.criterion hα
  have t := CoolSequence.point zero_lt_one (li.cold 1 zero_lt_one) trivial large pos cool shift o
  have z := li.sequence large pos cool shift o
  exact ⟨t,z.variance.mpr (z.entropy.mp t)⟩

variable [Nonempty d] [LinearOrder d]

/-- The index order only breaks ties between lattice sites of equal height.
The field, subsequence and measure do not depend on the cooling sequence. -/
structure SmoothLaws (mg : Measurable g) (bd : Bornology.IsBounded D)
    (x : Coordinates g) {U : Finset (Patch (region D))} (A : Partition U) : Prop where
  estimates : EdgeLaw.Laws mg bd (Sections D) x (Continuum.GraphArea.area A)
  layers : ∃ f : RootNormal.Field D, ∀ {L : ℕ → ℝ} {θ : ℕ → d → ℝ},
    Tendsto L atTop atTop → (∀ i, θ i ∈ unitCell) →
    ∃ (k : ℕ → ℕ) (σ : Measure (Layer d)), StrictMono k ∧
      RootCost.Represents mg bd x (Continuum.GraphArea.area A) (L ∘ k) (θ ∘ k) f σ
  untied : Avoids g (Continuum.GraphArea.area A) →
    Agreement mg bd x (Continuum.GraphArea.area A)
  rotations : ∀ᵐ u : Rotation (Space d) ∂haar _, RotationLaw.Universal (rotate u D)

def Conclusion (mg : Measurable g) (x : Coordinates g) :=
  ∀ {D : Set (d → ℝ)}, IsOpen D → ∀ bd : Bornology.IsBounded D, D.Nonempty →
    (Smooth (region D) → ∃ (U : Finset (Patch (region D))) (A : Partition U),
      SmoothLaws mg bd x A) ∧
    (FlatBoundary (region D) → interior (closure (region D)) = region D →
      ∃ A : CrossPoly.Cover (region D), EdgeLaw.Laws mg bd True x (CrossPoly.area A) ∧
        Agreement mg bd x (CrossPoly.area A))

theorem assemble (law : EdgeLaw.Conclusion mg x) : Conclusion mg x := by
  intro D op bd ne
  obtain ⟨s,p⟩ := law op bd ne
  constructor
  · intro sm
    obtain ⟨U,A,a⟩ := s sm
    obtain ⟨f⟩ := RootNormal.select bd sm
    exact ⟨U,A,a,⟨f,fun {_} {_} l c => RootCost.layers A op ne sm a l c f⟩,
      TangentLaw.all_shifts A op sm a,RotationLaw.almost_every op bd ne sm⟩
  · intro flat ro
    obtain ⟨A,a⟩ := p flat ro
    exact ⟨A,a,polyhedral A a⟩

/-- Theorems 1 and 2 use the same coordinates and area measure. -/
theorem theorem_two (he : ContDiff ℝ ∞ (lift e)) (reg : SlabResponse.Regular e μ) :
    ∃ x : Coordinates (fun z => e z-μ),
      Conclusion (WarmMoment.measurable_of_smooth (SlabResponse.shift he reg).1) x := by
  obtain ⟨x,w⟩ := EdgeLaw.theorem_one he reg
  exact ⟨x,assemble w⟩

#print axioms theorem_two

end Lattice.CrystalLaw
