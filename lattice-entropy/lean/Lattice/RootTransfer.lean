module

public import Lattice.RootSequence
public import Lattice.EdgeLaw

/-!
# Cooling transfer for the exact tangent-layer cost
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
namespace Lattice.RootTransfer

variable {d : Type*} [Fintype d] {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  {D : Set (d → ℝ)} {bnd : Bornology.IsBounded D}
variable {a : ℕ → Frame bnd X} {ν : FiniteMeasure (State X d)} {C : ℝ}
variable {p : X → d → ℝ}
variable [LinearOrder d] {g : UnitAddTorus d → ℝ} {mg : Measurable g}
  {T : ℕ → ℝ} {Q : ℕ → Finset (Grid d) → ℝ} {α : ℝ} {hα : 0 < α}
  {U : Finset (Patch (region D))} {τ : Measure (Sphere (EuclideanSpace ℝ d))}
  {x : Coordinates g}

theorem entropy_cost (h : Limit a p ν C) (f : RootNormal.Field D)
    (smooth : Smooth (region D)) {b : ℝ}
    (law : CoolLaw.Limits mg hα bnd (Sections D) x τ b)
    (pos : ∀ i, 0 ≤ T i) (cool : Tendsto T atTop (𝓝 0))
    (o : ∀ i, Observable (valid mg 0 (T i)) hα (Q i))
    (r : Rule (SiteTrace.trace (sea (Cooling.sea_meas mg 0)) (entropy α))) :
    Tendsto (entropyError bnd x τ α b (fun i => (a i).L) T (fun i => (a i).θ) Q)
      atTop (𝓝 (∫ z, RootLayer.cost f r z ∂sigma ν p f)) := by
  unfold entropyError
  rw [CoolSequence.transfer h.op zero_lt_one (law.cold 1 zero_lt_one) h.grows pos cool o]
  have t := EntropySampling.cooling D h.op bnd smooth (fun i => (a i).large)
    (fun i => (a i).cell) mg (LevelCooling.zero_level x.haarChart x.lower) pos cool hα o
  have l := t.add (RootIntegral.entropy_limit h f (Cooling.sea_meas mg 0) hα r)
  simpa only [zero_add,sub_add_cancel] using l

theorem variance_cost [Nonempty d] (h : Limit a p ν C) (f : RootNormal.Field D)
    (ne : D.Nonempty) (smooth : Smooth (region D)) (A : Partition U) (x : Coordinates g)
    (pos : ∀ i, 0 ≤ T i) (cool : Tendsto T atTop (𝓝 0))
    (r : Rule (SiteTrace.trace (sea (Cooling.sea_meas mg 0)) LayerTransfer.variance)) :
    Tendsto (varianceError bnd x (Continuum.GraphArea.area A)
      (fun i => (a i).L) T (fun i => (a i).θ)) atTop
      (𝓝 (∫ z, RootLayer.cost f r z ∂sigma ν p f)) := by
  have t := SamplingCooling.variance D h.op bnd smooth (fun i => (a i).large)
    (fun i => (a i).cell) mg (LevelCooling.zero_level x.haarChart x.lower) pos cool
  have m := CrossCriterion.mean_error A x h.op bnd ne smooth h.grows
    (fun i => (a i).large) pos cool
  have l := (t.add (RootIntegral.variance_limit h f (Cooling.sea_meas mg 0) r)).add m
  rw [zero_add,add_zero] at l
  refine l.congr ?_
  intro i
  simp only [varianceError,sub_add_cancel]
  change _ + (_ - CrossCriterion.prediction A x (a i).L (T i)) =
    _ - CrossCriterion.prediction A x (a i).L (T i)
  ring

#print axioms entropy_cost
#print axioms variance_cost

end Lattice.RootTransfer
