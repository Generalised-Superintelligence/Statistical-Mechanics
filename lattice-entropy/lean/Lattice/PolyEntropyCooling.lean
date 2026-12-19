module

public import Lattice.PolyEntropyComparison

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise
open Lattice.Crystal Lattice.Atoms Lattice.Rescale Lattice.ConvexSample Lattice.Symbol
open Lattice.SamplingFloor (error)
open Lattice.SamplingPoly (FlatBoundary)
open Continuum.Renyi (entropy)
open Lattice.EntropySampling (Observable)

namespace Lattice.PolyEntropy

variable {d : Type*} [Fintype d]

/-- The local excess of an absolutely continuous test carries its
sampling discrepancy continuously to the filled projection. -/
theorem excess_cooling (D : Set (d → ℝ)) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (flat : FlatBoundary (region D))
    {L : ℕ → ℝ} (size : ∀ n, 1 ≤ L n)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell)
    {e : UnitAddTorus d → ℝ} {μ : ℝ} (me : Measurable e)
    (null : volume {t | e t = μ} = 0)
    {T : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ T n) (cool : Tendsto T atTop (𝓝 0))
    {f : LayerTransfer.Test} (h : LayerTransfer.AC f) (z : LayerTransfer.ZeroBoundary f) :
    Tendsto (fun n =>
      error (SiteTrace.excess (Cooling.valid me μ (T n)) f) bnd (L n) (θ n) -
      error (SiteTrace.trace (sea (Cooling.sea_meas me μ)) f)
        bnd (L n) (θ n)) atTop (𝓝 0) := by
  have hT : Tendsto T atTop (𝓝[≥] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨cool,Eventually.of_forall nonneg⟩
  have v := continuity_of_cost D op bnd flat
    (fun n => SiteTrace.excess (Cooling.valid me μ (T n)) f)
    (SiteTrace.excess (sea (Cooling.sea_meas me μ)) f)
    size ht (fun ε p => hT.eventually (TraceLimit.cooling_excess_uniform me null h z ε p))
  rw [SamplingCooling.sea_excess_eq_trace (Cooling.sea_meas me μ) z] at v
  exact v

theorem variance_cooling (D : Set (d → ℝ)) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (flat : FlatBoundary (region D))
    {L : ℕ → ℝ} (size : ∀ n, 1 ≤ L n)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell)
    {e : UnitAddTorus d → ℝ} {μ : ℝ} (me : Measurable e)
    (null : volume {t | e t = μ} = 0)
    {T : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ T n) (cool : Tendsto T atTop (𝓝 0)) :
    Tendsto (fun n => areaInv d (L n) *
      (Surface.excess (Cooling.occupation e μ (T n)) (sites bnd (L n) (θ n)) -
       Surface.average (Cooling.occupation e μ (T n)) (sites bnd (L n))) -
      error (SiteTrace.trace (sea (Cooling.sea_meas me μ)) LayerTransfer.variance)
        bnd (L n) (θ n)) atTop (𝓝 0) := by
  have v := excess_cooling D op bnd flat size ht me null nonneg cool
    (f := LayerTransfer.variance) ⟨_,LayerTransfer.variance_primitive⟩ LayerTransfer.variance_zero
  refine v.congr' (Eventually.of_forall fun n => ?_)
  have eq : SiteTrace.excess (Cooling.valid me μ (T n)) LayerTransfer.variance =
      Surface.excess (Cooling.occupation e μ (T n)) :=
    funext (SiteTrace.excess_variance (Cooling.valid me μ (T n)))
  have err : error (SiteTrace.excess (Cooling.valid me μ (T n))
      LayerTransfer.variance) bnd (L n) (θ n) =
      areaInv d (L n) *
      (Surface.excess (Cooling.occupation e μ (T n)) (sites bnd (L n) (θ n)) -
        Surface.average (Cooling.occupation e μ (T n)) (sites bnd (L n))) := by
    unfold error
    rw [eq,SamplingCooling.sites_surface_average_eq_mean (Cooling.valid me μ (T n)) op bnd
      (zero_lt_one.trans_le (size n))]
  rw [err]

/-- The half mutual information obeys the same transfer for every
positive Rényi order. -/
theorem symmetric_cooling (D : Set (d → ℝ)) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (flat : FlatBoundary (region D))
    {L : ℕ → ℝ} (size : ∀ n, 1 ≤ L n)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell)
    {e : UnitAddTorus d → ℝ} {μ : ℝ} (me : Measurable e)
    (null : volume {t | e t = μ} = 0)
    {T : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ T n) (cool : Tendsto T atTop (𝓝 0))
    {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n =>
      error (OuterTrace.entropyM (Cooling.valid me μ (T n)) hα) bnd (L n) (θ n) -
      error (OuterTrace.entropyM (sea (Cooling.sea_meas me μ)) hα)
        bnd (L n) (θ n)) atTop (𝓝 0) := by
  have hT : Tendsto T atTop (𝓝[≥] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨cool,Eventually.of_forall nonneg⟩
  exact continuity_of_cost D op bnd flat
    (fun n => OuterTrace.entropyM (Cooling.valid me μ (T n)) hα)
    (OuterTrace.entropyM (sea (Cooling.sea_meas me μ)) hα) size ht
    (fun ε p => hT.eventually (OuterTrace.cooling_entropyM_uniform me null hα ε p))

/-- The choice between excess and the symmetric observable can vary
even along the cooling sequence. -/
theorem observable_cooling (D : Set (d → ℝ)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (flat : FlatBoundary (region D))
    {L : ℕ → ℝ} (size : ∀ n, 1 ≤ L n)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell)
    {e : UnitAddTorus d → ℝ} {μ : ℝ} (me : Measurable e)
    (null : volume {t | e t = μ} = 0)
    {T : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ T n) (cool : Tendsto T atTop (𝓝 0))
    {α : ℝ} (p : 0 < α) {q : ℕ → Finset (d → ℤ) → ℝ}
    (Q : ∀ n, Observable (Cooling.valid me μ (T n)) p (q n)) :
    Tendsto (fun n => error (q n) bnd (L n) (θ n) -
      error (SiteTrace.trace (sea (Cooling.sea_meas me μ)) (entropy α)) bnd (L n) (θ n))
      atTop (𝓝 0) := by
  have a := excess_cooling D op bnd flat size ht me null nonneg cool
    (TraceLimit.entropy_AC p) (TraceLimit.entropy_zeroBoundary p)
  have b := symmetric_cooling D op bnd flat size ht me null nonneg cool p
  rw [OuterPurity.entropyM_eq (Cooling.sea_meas me μ) p] at b
  rw [Metric.tendsto_nhds] at a b ⊢
  intro ε h
  filter_upwards [a ε h,b ε h] with n u v
  rcases Q n with t|t
  · rw [t]; exact u
  · rw [t]; exact v

#print axioms variance_cooling
#print axioms observable_cooling

end Lattice.PolyEntropy
