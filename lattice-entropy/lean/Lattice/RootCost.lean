module

public import Lattice.RootTransfer

/-!
# One measure for both observables, every Rényi order and every cooling rate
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
namespace Lattice.RootCost

variable {d : Type*} [Fintype d] [LinearOrder d] {D : Set (d → ℝ)}
  {bd : Bornology.IsBounded D} {g : UnitAddTorus d → ℝ}
  {mg : Measurable g} {x : Coordinates g} {U : Finset (Patch (region D))}
  {L : ℕ → ℝ} {θ : ℕ → d → ℝ} {τ : Measure (Sphere (EuclideanSpace ℝ d))}

structure Represents (mg : Measurable g) (bd : Bornology.IsBounded D)
    (x : Coordinates g) (τ : Measure (Sphere (EuclideanSpace ℝ d)))
    (L : ℕ → ℝ) (θ : ℕ → d → ℝ) (f : RootNormal.Field D)
    (σ : Measure (Layer d)) : Prop where
  finite : IsFiniteMeasure σ
  supported : ∀ᵐ z ∂σ, z ∈ RootLayer.valid f
  entropy : ∀ {T : ℕ → ℝ}, (∀ i, 0 ≤ T i) → Tendsto T atTop (𝓝 0) →
    ∀ {α : ℝ} (hα : 0 < α) {Q : ℕ → Finset (Grid d) → ℝ},
      (∀ i, Observable (Cooling.valid mg 0 (T i)) hα (Q i)) →
      ∀ r : Rule (SiteTrace.trace (sea (Cooling.sea_meas mg 0)) (entropy α)),
      Tendsto (entropyError bd x τ α (excess x τ α) L T θ Q)
        atTop (𝓝 (∫ z, RootLayer.cost f r z ∂σ))
  variance : ∀ {T : ℕ → ℝ}, (∀ i, 0 ≤ T i) → Tendsto T atTop (𝓝 0) →
    ∀ r : Rule (SiteTrace.trace (sea (Cooling.sea_meas mg 0)) LayerTransfer.variance),
      Tendsto (varianceError bd x τ L T θ) atTop (𝓝 (∫ z, RootLayer.cost f r z ∂σ))

variable [Nonempty d]

/-- The subsequence and measure are chosen using only the cut, scale
and shifts. They work simultaneously for all the indicated tests. -/
theorem layers (A : Partition U) (op : IsOpen D) (ne : D.Nonempty)
    (smooth : Smooth (region D)) (law : EdgeLaw.Laws mg bd (Sections D) x
      (Continuum.GraphArea.area A))
    (large : Tendsto L atTop atTop) (cell : ∀ i, θ i ∈ unitCell)
    (f : RootNormal.Field D) :
    ∃ (k : ℕ → ℕ) (σ : Measure (Layer d)), StrictMono k ∧
      Represents mg bd x (Continuum.GraphArea.area A) (L ∘ k) (θ ∘ k) f σ := by
  obtain ⟨_,_,a,ν,k,hk,h,e,t⟩ := RootSequence.pick op bd smooth large cell
  have el : L ∘ k = (fun i => (a i).L) := funext fun i => (e i).symm
  have et : θ ∘ k = (fun i => (a i).θ) := funext fun i => (t i).symm
  refine ⟨k,sigma ν Subtype.val f,hk,?_⟩
  rw [el,et]
  exact ⟨inferInstance,RootIntegral.supported _ _ _,
    fun {_} pos cool {_} hα {_} o r => entropy_cost h f smooth (law.criterion hα) pos cool o r,
    fun {_} pos cool r => variance_cost (mg := mg) h f ne smooth A x pos cool r⟩

theorem regular_layers (mg : Measurable g) (hg : ContDiff ℝ ∞ (lift g))
    (reg : SlabResponse.Regular g 0) (x : Coordinates g) (A : Partition U)
    (op : IsOpen D) (bd : Bornology.IsBounded D) (ne : D.Nonempty)
    (smooth : Smooth (region D)) (large : Tendsto L atTop atTop)
    (cell : ∀ i, θ i ∈ unitCell) :
    ∃ (f : RootNormal.Field D) (k : ℕ → ℕ) (σ : Measure (Layer d)), StrictMono k ∧
      Represents mg bd x (Continuum.GraphArea.area A) (L ∘ k) (θ ∘ k) f σ := by
  obtain ⟨f⟩ := RootNormal.select bd smooth
  exact ⟨f,layers A op ne smooth
    (EdgeLaw.smooth mg hg reg x A op bd ne smooth) large cell f⟩

#print axioms regular_layers

end Lattice.RootCost
