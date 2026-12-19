module

public import Lattice.WarmCoefficient
public import Lattice.WarmSmooth

/-!
# The shift average of bulk-subtracted entropy at fixed positive temperature
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology UnitAddTorus
open scoped Classical Pointwise ContDiff
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Continuum.Directions (width)
open Continuum.Renyi (entropy)
open Lattice.Atoms (region vec)
open Lattice.ConvexSample (sites)
open Lattice.Rescale (areaInv)
open Lattice.Crystal Lattice.Symbol
open Lattice.ColdVariance (halfArea)
open Lattice.WarmMeanApprox (normalizedMean)
open Lattice.WarmBoundary (B FirstMoment PowerMoments)
open Lattice.LayerTransfer (variance)
namespace Lattice.WarmLocal

variable {d : Type*} [Fintype d] {e : UnitAddTorus d → ℝ} {μ T : ℝ}
    {D : Set (d → ℝ)} {S : Finset (Patch (region D))} (A : Partition S)
    (op : IsOpen D) (bd : Bornology.IsBounded D) (sm : Smooth (region D))
    (he : ContDiff ℝ ∞ (e ∘ Angular.wrap)) (p : 0 < T)

include op sm he p

/-- Each positive temperature is fixed before taking the thermodynamic limit. -/
theorem entropy_mean {α : ℝ} (hα : 0 < α) :
    let ha := Cooling.valid (WarmMoment.measurable_of_smooth he) μ T
    Tendsto (fun L => areaInv d L *
      ShiftTrace.mean (SiteTrace.excess ha (entropy α)) (sites bd L))
      atTop (𝓝 (B (Cooling.occupation e μ T) (entropy α) A)) := by
  obtain ⟨hc,hm,u,v,hu,hv,h⟩ := WarmSmooth.thermal_data (μ:=μ) he p
  exact WarmCoefficient.entropy_limit A _ hc hm op bd sm hu hv h hα

theorem variance_mean :
    let ha := Cooling.valid (WarmMoment.measurable_of_smooth he) μ T
    Tendsto (fun L => areaInv d L *
      ShiftTrace.mean (SiteTrace.excess ha variance) (sites bd L))
      atTop (𝓝 (B (Cooling.occupation e μ T) variance A)) := by
  obtain ⟨hc,hm,_⟩ := WarmSmooth.thermal_data (μ:=μ) he p
  exact WarmCoefficient.variance_limit A _ hc hm op bd sm

#print axioms entropy_mean
#print axioms variance_mean

end Lattice.WarmLocal
