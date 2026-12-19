module

public import Lattice.CropRemainderMean
public import Lattice.CrossPolySymmetric
public import Lattice.CropTube

/-! Common fixed-temperature variance-subtracted trace limit on polyhedral windows. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory UnitAddTorus
open scoped Classical ContDiff Lattice.Symbol
open Lattice.Symbol Lattice.Crystal Lattice.Rescale Lattice.ConvexSample
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Lattice.Atoms (region)
open Lattice.CrossPoly (Cover)
open Lattice.CropRemainder (q m)
namespace Lattice.CropRemainderPoly

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}
    {e : UnitAddTorus d → ℝ} {μ α T : ℝ}

def coefficient (e : UnitAddTorus d → ℝ) (μ α T : ℝ) (A : Cover (region D)) : ℝ :=
  CrossPoly.B (Cooling.occupation e μ T) (entropy α) A -
    weight α * CrossPoly.B (Cooling.occupation e μ T) LayerTransfer.variance A

theorem variance_mean (me : Measurable e) (he : ContDiff ℝ ∞ (e ∘ Angular.wrap))
    (ht : 0 < T) (A : Cover (region D)) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (regular : interior (closure (region D)) = region D) :
    Tendsto (fun L : ℝ => areaInv d L *
      ShiftTrace.mean (Surface.excess (Cooling.occupation e μ T)) (sites bnd L)) atTop
      (𝓝 (CrossPoly.B (Cooling.occupation e μ T) LayerTransfer.variance A)) := by
  let h := Cooling.valid me μ T
  have eq : SiteTrace.excess h LayerTransfer.variance =
      Surface.excess (Cooling.occupation e μ T) := funext (SiteTrace.excess_variance h)
  obtain ⟨hc,hm,_⟩ := WarmSmooth.thermal_data (μ := μ) he ht
  have hv := CrossPoly.variance_limit A h hc hm op bnd regular
  simpa only [WarmMeanApprox.normalizedMean,eq] using hv

theorem q_mean_limit (me : Measurable e) (he : ContDiff ℝ ∞ (e ∘ Angular.wrap))
    (hα : 0 < α) (ht : 0 < T) (A : Cover (region D)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (regular : interior (closure (region D)) = region D) :
    Tendsto (fun L : ℝ => areaInv d L * ShiftTrace.mean (q me μ α T) (sites bnd L))
      atTop (𝓝 (coefficient e μ α T A)) := by
  obtain ⟨hc,hm,u,v,hu,hv,hr⟩ := WarmSmooth.thermal_data (μ := μ) he ht
  have hvar := variance_mean (μ:=μ) me he ht A op bnd regular
  have h := (CrossPoly.entropy_limit A (Cooling.valid me μ T) hc hm op bnd regular hu hv hr hα).sub
    (hvar.const_mul (weight α))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hl
  exact (CropRemainder.mean_sub_mul op bnd hl _ _ _).symm

theorem m_mean_limit (me : Measurable e) (he : ContDiff ℝ ∞ (e ∘ Angular.wrap))
    (hα : 0 < α) (ht : 0 < T) (A : Cover (region D)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (regular : interior (closure (region D)) = region D) :
    Tendsto (fun L : ℝ => areaInv d L * ShiftTrace.mean (m me μ hα T) (sites bnd L))
      atTop (𝓝 (coefficient e μ α T A)) := by
  have hv := variance_mean (μ := μ) me he ht A op bnd regular
  have h := (CrossPoly.entropy_symmetric (μ := μ) A op bnd regular he ht hα).sub
    (hv.const_mul (weight α))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hl
  exact (CropRemainder.mean_sub_mul op bnd hl _ _ _).symm

theorem uniform_tube (A : Cover (region D)) (bnd : Bornology.IsBounded D) :
    CropTube.Uniform D bnd :=
  CropTube.active_flat D bnd ⟨A.F,A.unit,fun x hx => A.contains x hx⟩

end Lattice.CropRemainderPoly
#print axioms Lattice.CropRemainderPoly.q_mean_limit
#print axioms Lattice.CropRemainderPoly.m_mean_limit
#print axioms Lattice.CropRemainderPoly.uniform_tube
