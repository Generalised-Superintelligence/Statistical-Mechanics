module

public import Lattice.TangentExit
public import Lattice.RootCost

/-!
# Geometric prediction at every shift under the tangency hypothesis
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
namespace Lattice.TangentLaw

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}
  {bd : Bornology.IsBounded D} {g : UnitAddTorus d → ℝ}
  {mg : Measurable g} {x : Coordinates g} {U : Finset (Patch (region D))}
  {L : ℕ → ℝ} {θ : ℕ → d → ℝ} {τ : Measure (Sphere (EuclideanSpace ℝ d))}
variable {α : ℝ} {hα : 0 < α} {T : ℕ → ℝ} {Q : ℕ → Finset (Grid d) → ℝ}

def Avoids (g : UnitAddTorus d → ℝ) (τ : Measure (Sphere (EuclideanSpace ℝ d))) :=
  ∀ h : Grid d, h ≠ 0 → kernel g h ≠ 0 → NoTie τ (vec h)

def Agreement (mg : Measurable g) (bd : Bornology.IsBounded D)
    (x : Coordinates g) (τ : Measure (Sphere (EuclideanSpace ℝ d))) :=
  ∀ {L T : ℕ → ℝ} {θ : ℕ → d → ℝ} {α : ℝ} (hα : 0 < α)
    {Q : ℕ → Finset (Grid d) → ℝ},
    Tendsto L atTop atTop → (∀ i, 0 ≤ T i) → Tendsto T atTop (𝓝 0) →
    (∀ i, θ i ∈ unitCell) → (∀ i, Observable (Cooling.valid mg 0 (T i)) hα (Q i)) →
    Tendsto (entropyError bd x τ α (excess x τ α) L T θ Q) atTop (𝓝 0) ∧
    Tendsto (varianceError bd x τ L T θ) atTop (𝓝 0)

theorem flat (A : Partition U) (op : IsOpen D) (smooth : Smooth (region D))
    (law : EdgeLaw.Laws mg bd (Sections D) x (Continuum.GraphArea.area A))
    (good : ∀ h : Grid d, h ≠ 0 → kernel g h ≠ 0 → FlatWidth (halfArea A) h) :
    Agreement mg bd x (Continuum.GraphArea.area A) := by
  intro L T θ α hα Q large pos cool shift o
  have w := (law.criterion hα).sequence large pos cool shift o
  have c (h : Grid d) (k : kernel g h ≠ 0) :
      CoolCriterion.exits bd (Continuum.GraphArea.area A) L θ h 0 := by
    rw [CoolCriterion.exits,add_zero]
    exact TangentExit.exits A op bd smooth large shift (fun ne => good h ne k)
  exact ⟨w.entropy.mpr c,w.variance.mpr c⟩

theorem all_shifts (A : Partition U) (op : IsOpen D) (smooth : Smooth (region D))
    (law : EdgeLaw.Laws mg bd (Sections D) x (Continuum.GraphArea.area A))
    (good : Avoids g (Continuum.GraphArea.area A)) :
    Agreement mg bd x (Continuum.GraphArea.area A) := by
  apply flat A op smooth law
  intro h ne k
  apply TangentNull.flat_of_null
  rw [NoTie,ae_iff]
  exact Measure.smul_absolutelyContinuous (ae_iff.mp (good h ne k))

theorem regular [Nonempty d] (mg : Measurable g) (hg : ContDiff ℝ ∞ (lift g))
    (reg : SlabResponse.Regular g 0) (x : Coordinates g) (A : Partition U)
    (op : IsOpen D) (bd : Bornology.IsBounded D) (ne : D.Nonempty)
    (smooth : Smooth (region D)) (good : Avoids g (Continuum.GraphArea.area A)) :
    Agreement mg bd x (Continuum.GraphArea.area A) :=
  all_shifts A op smooth (EdgeLaw.smooth mg hg reg x A op bd ne smooth) good

#print axioms regular

end Lattice.TangentLaw
