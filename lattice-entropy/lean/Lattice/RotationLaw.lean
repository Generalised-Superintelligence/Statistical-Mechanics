module

public import Lattice.RotationWidth

/-!
# Haar-almost every rotation works at all shifts and cooling rates
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical ENNReal NNReal
open Lattice.OrderCost Lattice.SiteChange Lattice.LocalRule
open Lattice.RootOrder Lattice.RootSlices
open Lattice.RootBorel Lattice.RootBits
open scoped Pointwise
open Lattice.RootSelect Lattice.Crystal Lattice.ConvexSample Lattice.Rescale
open Lattice.ShiftTrace (cell_measurable sites_integrable cell_const)
open Lattice.RootMix
open Lattice.RootAverage
open Lattice.RootLimit
attribute [local instance] Lattice.RootLimit.state_borel
open Lattice.PlaneLimit Lattice.Atoms
open Lattice.RootNormal (height)
open Lattice.RootPlane
open Lattice.RootMark
open Lattice.RootSide
open Lattice.RootProfile
open Lattice.RootTypical
open Lattice.RootIdentity
open Lattice.RootLayer
open Lattice.CropBox (Grid)
open Lattice.Cooling (occupation valid)
open Lattice.LevelChart (lift Coordinates)
open Continuum.Renyi (entropy)
open Continuum.GraphWindow (Smooth Patch)
open Continuum.GraphWeights (Partition)
open Lattice.EntropySampling (Observable)
open Lattice.SampleRemainder (Sections)
open Lattice.CoolCriterion (entropyError varianceError)
open Lattice.RootIntegral (sigma)
open Lattice.Symbol (sea)
open Continuum.Directions (Sphere)
open Lattice.PulseLaw (excess)
open scoped ContDiff
open Lattice.RootTransfer
open Lattice.ColdVariance (halfArea)
open Lattice.TangentWidth (NoTie)
open Lattice.TangentNull (FlatWidth)
open Lattice.CoolCriterion (kernel)
open scoped RealInnerProductSpace
open Lattice.RotationGroup
open Lattice.RotationCut (Space rotate)
open Lattice.TangentLaw (Agreement Avoids)
namespace Lattice.RotationLaw

variable {d : Type*} [Fintype d] [Nonempty d] {D : Set (d → ℝ)}

/-- The exceptional set of rotations is independent of the dispersion,
choice of observable, Rényi order, temperature sequence and shifts. -/
def Universal (D : Set (d → ℝ)) :=
  ∃ (bd : Bornology.IsBounded D) (U : Finset (Patch (region D))) (A : Partition U),
    IsOpen D ∧ D.Nonempty ∧ Smooth (region D) ∧
    ∀ {g : UnitAddTorus d → ℝ} (mg : Measurable g), ContDiff ℝ ∞ (lift g) →
      SlabResponse.Regular g 0 → ∀ x : Coordinates g,
      Agreement mg bd x (Continuum.GraphArea.area A)

theorem almost_every (o : IsOpen D) (b : Bornology.IsBounded D)
    (ne : D.Nonempty) (sm : Smooth (region D)) :
    ∀ᵐ u : Rotation (Space d) ∂haar _, Universal (rotate u D) := by
  obtain ⟨U,c⟩ := Continuum.GraphAtlas.atlas (Atoms.bounded b) sm
  obtain ⟨A⟩ := Continuum.GraphWeights.exists_partition c
  filter_upwards [RotationWidth.flat A o b sm] with u hu
  have op := RotationCut.op u o
  have bd := RotationCut.bounded u b
  have nonempty := RotationCut.inhabited u ne
  have s := RotationCut.smooth u sm
  obtain ⟨V,v⟩ := Continuum.GraphAtlas.atlas (Atoms.bounded bd) s
  obtain ⟨B⟩ := Continuum.GraphWeights.exists_partition v
  refine ⟨bd,V,B,op,nonempty,s,?_⟩
  intro g mg hg reg x
  exact TangentLaw.flat B op s (EdgeLaw.smooth mg hg reg x B op bd nonempty s)
    (fun h nz _ => hu B h nz)

#print axioms almost_every

end Lattice.RotationLaw
