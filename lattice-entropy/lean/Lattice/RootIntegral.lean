module

public import Lattice.RootLayer
public import Lattice.WindowTests

/-!
# The tangent-layer formula for every local statistic with a vacant complete past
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
open Lattice.RootNormal
open Lattice.RootPlane
open Lattice.RootMark
open Lattice.RootSide
open Lattice.RootProfile
open Lattice.RootTypical
open Lattice.RootIdentity
open Lattice.RootLayer
namespace Lattice.RootIntegral

variable {d : Type*} [Fintype d] {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  {D : Set (d → ℝ)} {bnd : Bornology.IsBounded D}
variable {a : ℕ → Frame bnd X} {ν : FiniteMeasure (State X d)} {C : ℝ}
variable {p : X → d → ℝ}

def sigma (ν : FiniteMeasure (State X d)) (p : X → d → ℝ)
    (f : RootNormal.Field D) : Measure (Layer d) :=
  ((ν : Measure (State X d)).map (proj p)).restrict (valid f)

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
instance finite (ν : FiniteMeasure (State X d)) (p : X → d → ℝ)
    (f : RootNormal.Field D) : IsFiniteMeasure (sigma ν p f) := by
  unfold sigma
  infer_instance

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
theorem supported (ν : FiniteMeasure (State X d)) (p : X → d → ℝ)
    (f : RootNormal.Field D) : ∀ᵐ z ∂sigma ν p f, z ∈ valid f :=
  ae_restrict_mem (valid_meas f)

variable [LinearOrder d] {q : Finset (d → ℤ) → ℝ}

theorem identify (h : Limit a p ν C) (f : RootNormal.Field D) (r : Rule q)
    (vacant : ∀ ψ, r.γ (lower ψ) = 0) :
    (∫ z, value r (fun x => height (f.normal (p x))) z ∂(ν : Measure (State X d))) =
      ∫ z, RootLayer.cost f r z ∂sigma ν p f := by
  have m := proj_meas h.iso.continuous.measurable
  rw [sigma,← integral_indicator (valid_meas f),integral_map m.aemeasurable
    (((cost_meas f r).indicator (valid_meas f)).aestronglyMeasurable)]
  apply integral_congr_ae
  filter_upwards [typical h f] with z hz
  rw [identity r _ z hz.2 vacant]
  by_cases s : Split (height (f.normal (p z.1))) (bits z.2.1)
  · rw [indicator_of_mem (show proj p z ∈ valid f from ⟨hz.1,hz.2.first,s⟩)]
    rfl
  · rw [indicator_of_notMem (show proj p z ∉ valid f from fun u => s u.2.2)]
    exact zero_off r hz.2.first s

theorem limit (h : Limit a p ν C) (f : RootNormal.Field D) (r : Rule q)
    (vacant : ∀ ψ, r.γ (lower ψ) = 0) :
    Tendsto (fun i => SamplingFloor.error q bnd (a i).L (a i).θ) atTop
      (𝓝 (∫ z, RootLayer.cost f r z ∂sigma ν p f)) := by
  rw [← identify h f r vacant]
  exact RootMark.formula h f r

open Lattice.Symbol Lattice.LayerTransfer Continuum.Renyi

theorem entropy_limit (h : Limit a p ν C) (f : RootNormal.Field D)
    {S : Set (UnitAddTorus d)} (m : MeasurableSet S) {α : ℝ} (hα : 0 < α)
    (r : Rule (SiteTrace.trace (sea m) (entropy α))) :
    Tendsto (fun i => SamplingFloor.error (SiteTrace.trace (sea m) (entropy α))
      bnd (a i).L (a i).θ) atTop (𝓝 (∫ z, RootLayer.cost f r z ∂sigma ν p f)) :=
  limit h f r (WindowTests.entropy_vacancy m hα r)

theorem variance_limit (h : Limit a p ν C) (f : RootNormal.Field D)
    {S : Set (UnitAddTorus d)} (m : MeasurableSet S)
    (r : Rule (SiteTrace.trace (sea m) variance)) :
    Tendsto (fun i => SamplingFloor.error (SiteTrace.trace (sea m) variance)
      bnd (a i).L (a i).θ) atTop (𝓝 (∫ z, RootLayer.cost f r z ∂sigma ν p f)) :=
  limit h f r (WindowTests.variance_vacancy m r)

#print axioms entropy_limit
#print axioms variance_limit

end Lattice.RootIntegral
