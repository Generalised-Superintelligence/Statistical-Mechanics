module

public import Lattice.CropRemainderBound

/-!
# The common fixed-temperature limit of the two variance-subtracted traces
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory UnitAddTorus
open scoped Classical ContDiff Lattice.Symbol
open Lattice.Symbol Lattice.Crystal Lattice.Rescale Lattice.ConvexSample
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Lattice.Atoms (region)
namespace Lattice.CropRemainder

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {S : Finset (Patch (region D))}

theorem mean_sub_mul (op : IsOpen D) (bnd : Bornology.IsBounded D) {L : ℝ} (hl : 0 < L)
    (f g : Finset (d → ℤ) → ℝ) (c : ℝ) :
    areaInv d L * ShiftTrace.mean (fun A => f A-c*g A) (sites bnd L) =
      areaInv d L * ShiftTrace.mean f (sites bnd L) -
        c * (areaInv d L * ShiftTrace.mean g (sites bnd L)) := by
  have fi := ShiftTrace.sites_integrable op bnd hl f
  have gi := ShiftTrace.sites_integrable op bnd hl g
  unfold ShiftTrace.mean
  rw [integral_sub fi (gi.const_mul c),integral_const_mul]
  ring

variable {e : UnitAddTorus d → ℝ} {μ α T : ℝ}

theorem variance_mean (me : Measurable e) (he : ContDiff ℝ ∞ (e ∘ Angular.wrap))
    (ht : 0 < T) (A : Partition S) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (smooth : Smooth (region D)) :
    Tendsto (fun L : ℝ => areaInv d L *
      ShiftTrace.mean (Surface.excess (Cooling.occupation e μ T)) (sites bnd L)) atTop
      (𝓝 (WarmBoundary.B (Cooling.occupation e μ T) LayerTransfer.variance A)) := by
  let h := Cooling.valid me μ T
  have eq : SiteTrace.excess h LayerTransfer.variance =
      Surface.excess (Cooling.occupation e μ T) := funext (SiteTrace.excess_variance h)
  have hv := WarmLocal.variance_mean (μ := μ) A op bnd smooth he ht
  simpa only [h,eq] using hv

/-- Both finite-set entropy remainders have the same boundary coefficient
at every fixed strictly positive temperature. -/
theorem q_mean_limit (me : Measurable e) (he : ContDiff ℝ ∞ (e ∘ Angular.wrap))
    (hα : 0 < α) (ht : 0 < T) (A : Partition S) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (smooth : Smooth (region D)) :
    Tendsto (fun L : ℝ => areaInv d L * ShiftTrace.mean (q me μ α T) (sites bnd L))
      atTop (𝓝 (coefficient e μ α T A)) := by
  have hv := variance_mean (μ := μ) me he ht A op bnd smooth
  have h := (WarmLocal.entropy_mean (μ := μ) A op bnd smooth he ht hα).sub
    (hv.const_mul (weight α))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hl
  exact (mean_sub_mul op bnd hl _ _ _).symm

theorem m_mean_limit (me : Measurable e) (he : ContDiff ℝ ∞ (e ∘ Angular.wrap))
    (hα : 0 < α) (ht : 0 < T) (A : Partition S) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (smooth : Smooth (region D)) :
    Tendsto (fun L : ℝ => areaInv d L * ShiftTrace.mean (m me μ hα T) (sites bnd L))
      atTop (𝓝 (coefficient e μ α T A)) := by
  have hv := variance_mean (μ := μ) me he ht A op bnd smooth
  have h := (WarmFixed.entropy_symmetric (μ := μ) A op bnd smooth he ht hα).sub
    (hv.const_mul (weight α))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hl
  exact (mean_sub_mul op bnd hl _ _ _).symm

end Lattice.CropRemainder
