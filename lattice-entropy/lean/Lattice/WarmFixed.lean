module

public import Lattice.WarmLocal
public import Lattice.WarmOuterMean
public import Lattice.WarmOuterWalk
public import Lattice.WarmOuterApprox

/-!
# The symmetric entropy has the same boundary coefficient at fixed temperature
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
open Lattice.WarmOuterApprox (halfTriple mean)
open Lattice.WarmOuterMean (exteriorExcess)
namespace Lattice.WarmFixed

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}
    {D : Set (d → ℝ)} {S : Finset (Patch (region D))} (A : Partition S)
    (ha : Occupation a) (hc : Continuous a) (hm : PowerMoments a)

def symmPower (ha : Occupation a) (k : ℕ) (E : Finset (d → ℤ)) :=
  (SiteTrace.excess ha (fun t => t^k) E + exteriorExcess a k E)/2

include hm in
theorem exhaustion_limit (U : ℕ → Finset (d → ℤ)) (hU : OuterTrace.Exhausts U)
    (k : ℕ) (E : Finset (d → ℤ)) :
    Tendsto (fun n => halfTriple ha E (U n) (fun t => t^k)) atTop (𝓝 (symmPower ha k E)) := by
  have h := WarmOuterWalk.outer_limit ha
    (ColdMean.summable_coeff_norm (fun _ => norm_nonneg _) (WarmCoefficient.first hm)) E U hU k
  show Tendsto _ _ (𝓝 ((SiteTrace.excess ha (fun t => t^k) E + exteriorExcess a k E)/2))
  refine ((tendsto_const_nhds (x:=SiteTrace.excess ha (fun t => t^k) E) |>.add h).div_const 2).congr' ?_
  apply Eventually.of_forall
  intro n
  unfold halfTriple SiteTrace.excess
  ring

variable (op : IsOpen D) (bd : Bornology.IsBounded D) (sm : Smooth (region D))
include op sm

include hc hm in
theorem symm_limit (k : ℕ) :
    Tendsto (fun L : ℝ => mean bd L (symmPower ha k)) atTop (𝓝 (B a (fun t => t^k) A)) := by
  have h1 := WarmCoefficient.power A ha hc hm op bd sm k
  have h2 := (WarmOuterMean.monomial_limit_and_summability op bd sm A ha
    (WarmCoefficient.first hm) k).2
  rw [WarmCoefficient.monomial A ha hc hm] at h2
  have h := (h1.add h2).div_const 2
  rw [show (B a (fun t => t^k) A + B a (fun t => t^k) A)/2 =
       B a (fun t => t^k) A by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  have hq := ShiftTrace.sites_integrable op bd hL (SiteTrace.excess ha (fun t => t^k))
  have hp := ShiftTrace.sites_integrable op bd hL (exteriorExcess a k)
  unfold mean normalizedMean ShiftTrace.mean symmPower
  rw [integral_div,integral_add hq hp]
  ring

theorem entropy_symmetric {e : UnitAddTorus d → ℝ} {μ T : ℝ}
    (he : ContDiff ℝ ∞ (e ∘ Angular.wrap)) (p : 0 < T) {α : ℝ} (hα : 0 < α) :
    let h := Cooling.valid (WarmMoment.measurable_of_smooth he) μ T
    Tendsto (fun L => areaInv d L * ShiftTrace.mean (OuterTrace.entropyM h hα) (sites bd L))
      atTop (𝓝 (B (Cooling.occupation e μ T) (entropy α) A)) := by
  intro h
  obtain ⟨c,m,u,v,hu,hv,r⟩ := WarmSmooth.thermal_data (μ:=μ) he p
  let U := InsertionLimit.exhaust (d → ℤ)
  have hU : OuterTrace.Exhausts U := fun i => InsertionLimit.exhaust_eventually i
  exact WarmOuterApprox.entropy_limit h c m hu hv r hα A op bd U hU
    (symmPower h) (exhaustion_limit h m U hU) (symm_limit A h c m op bd sm)
    (WarmCoefficient.variance_limit A h c m op bd sm)

#print axioms entropy_symmetric

end Lattice.WarmFixed
