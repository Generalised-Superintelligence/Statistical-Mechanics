module

public import Lattice.SamplingFloor
public import Lattice.SiteTraceMatrix
public import Lattice.TraceLimitEntropy
public import Lattice.OuterTrace

/-!
# Cooling preserves the area-normalized sampling discrepancy

Uniform convergence of insertion costs transfers to arbitrary moving
sample scales and shifts. The bulk vanishes for a projection symbol and
a test with zero endpoint values. The variance shift average agrees
with the real integral of its nonnegative excess.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical Pointwise
open Lattice.Crystal Lattice.ConvexSample Lattice.Rescale Lattice.Atoms Lattice.Symbol
namespace Lattice.SamplingCooling

variable {d : Type*} [Fintype d]

/-- A filled occupation only takes the endpoint values, so its bulk term
vanishes for a zero-boundary test. -/
theorem sea_excess_eq_trace {E : Set (UnitAddTorus d)} (meas : MeasurableSet E)
    {f : LayerTransfer.Test} (z : LayerTransfer.ZeroBoundary f) :
    SiteTrace.excess (Symbol.sea meas) f = SiteTrace.trace (Symbol.sea meas) f := by
  have h : ∀ t : UnitAddTorus d, f (Symbol.filled E t) = 0 := by
    intro t
    by_cases ht : t ∈ E
    · simp [Symbol.filled,indicator_of_mem ht,z.2]
    · simp [Symbol.filled,indicator_of_notMem ht,z.1]
  have bulk : (∫ t, f (Symbol.filled E t)) = 0 := by
    simp_rw [h,integral_zero]
  funext S
  unfold SiteTrace.excess
  rw [bulk,mul_zero,sub_zero]

/-- The thermal variance excess is a nonnegative weighted crossing count. -/
theorem surface_nonnegative {a : UnitAddTorus d → ℝ} (ha : Symbol.Occupation a)
    (S : Finset (d → ℤ)) : 0 ≤ Surface.excess a S := by
  unfold Surface.excess
  rw [Symbol.variance ha]
  exact tsum_nonneg (fun x => mul_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg _))

theorem surface_average_eq_mean {a : UnitAddTorus d → ℝ} (ha : Symbol.Occupation a)
    (A : (d → ℝ) → Finset (d → ℤ))
    (h : IntegrableOn (fun θ => Surface.excess a (A θ)) unitCell) :
    Surface.average a A = ShiftTrace.mean (Surface.excess a) A := by
  symm
  exact integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (fun θ => surface_nonnegative ha (A θ))) h.aestronglyMeasurable

theorem sites_surface_average_eq_mean {a : UnitAddTorus d → ℝ} (ha : Symbol.Occupation a)
    {D : Set (d → ℝ)} (op : IsOpen D) (bnd : Bornology.IsBounded D)
    {L : ℝ} (p : 0 < L) :
    Surface.average a (sites bnd L) = ShiftTrace.mean (Surface.excess a) (sites bnd L) :=
  surface_average_eq_mean ha _ (ShiftTrace.sites_integrable op bnd p (Surface.excess a))

/-- The normalized discrepancy of an absolutely continuous spectral excess
transfers to the bare zero-temperature trace under cooling. -/
theorem excess (D : Set (d → ℝ)) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (region D))
    {L : ℕ → ℝ} (size : ∀ n, 1 ≤ L n)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell)
    {e : UnitAddTorus d → ℝ} {μ : ℝ} (me : Measurable e)
    (null : volume {t | e t = μ} = 0)
    {T : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ T n) (cool : Tendsto T atTop (𝓝 0))
    {f : LayerTransfer.Test} (h : LayerTransfer.AC f) (z : LayerTransfer.ZeroBoundary f) :
    Tendsto (fun n =>
      SamplingFloor.error (SiteTrace.excess (Cooling.valid me μ (T n)) f) bnd (L n) (θ n) -
      SamplingFloor.error (SiteTrace.trace (Symbol.sea (Cooling.sea_meas me μ)) f)
        bnd (L n) (θ n)) atTop (𝓝 0) := by
  have hT : Tendsto T atTop (𝓝[≥] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨cool,Eventually.of_forall nonneg⟩
  have v := ShiftTrace.continuity_of_cost D op bnd smooth
    (fun n => SiteTrace.excess (Cooling.valid me μ (T n)) f)
    (SiteTrace.excess (Symbol.sea (Cooling.sea_meas me μ)) f)
    size ht (fun ε p => hT.eventually (TraceLimit.cooling_excess_uniform me null h z ε p))
  rw [sea_excess_eq_trace (Cooling.sea_meas me μ) z] at v
  refine v.congr' (Eventually.of_forall fun n => ?_)
  unfold SamplingFloor.error
  ring

/-- The same convergence, with the thermal variance and its existing
nonnegative shift average on the warm side. -/
theorem variance (D : Set (d → ℝ)) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (region D))
    {L : ℕ → ℝ} (size : ∀ n, 1 ≤ L n)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell)
    {e : UnitAddTorus d → ℝ} {μ : ℝ} (me : Measurable e)
    (null : volume {t | e t = μ} = 0)
    {T : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ T n) (cool : Tendsto T atTop (𝓝 0)) :
    Tendsto (fun n => areaInv d (L n) *
      (Surface.excess (Cooling.occupation e μ (T n)) (sites bnd (L n) (θ n)) -
       Surface.average (Cooling.occupation e μ (T n)) (sites bnd (L n))) -
      SamplingFloor.error
        (SiteTrace.trace (Symbol.sea (Cooling.sea_meas me μ)) LayerTransfer.variance)
        bnd (L n) (θ n)) atTop (𝓝 0) := by
  have v := excess D op bnd smooth size ht me null nonneg cool
    (f := LayerTransfer.variance) ⟨_,LayerTransfer.variance_primitive⟩ LayerTransfer.variance_zero
  refine v.congr' (Eventually.of_forall fun n => ?_)
  have eq : SiteTrace.excess (Cooling.valid me μ (T n)) LayerTransfer.variance =
      Surface.excess (Cooling.occupation e μ (T n)) :=
    funext (SiteTrace.excess_variance (Cooling.valid me μ (T n)))
  have err : SamplingFloor.error (SiteTrace.excess (Cooling.valid me μ (T n))
      LayerTransfer.variance) bnd (L n) (θ n) =
      areaInv d (L n) *
      (Surface.excess (Cooling.occupation e μ (T n)) (sites bnd (L n) (θ n)) -
        Surface.average (Cooling.occupation e μ (T n)) (sites bnd (L n))) := by
    unfold SamplingFloor.error
    rw [eq,sites_surface_average_eq_mean (Cooling.valid me μ (T n)) op bnd
      (zero_lt_one.trans_le (size n))]
  rw [err]

/-- The half mutual-information trace obeys the same cooling transfer
for every positive Rényi order. -/
theorem symmetric (D : Set (d → ℝ)) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (region D))
    {L : ℕ → ℝ} (size : ∀ n, 1 ≤ L n)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell)
    {e : UnitAddTorus d → ℝ} {μ : ℝ} (me : Measurable e)
    (null : volume {t | e t = μ} = 0)
    {T : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ T n) (cool : Tendsto T atTop (𝓝 0))
    {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n =>
      SamplingFloor.error (OuterTrace.entropyM (Cooling.valid me μ (T n)) hα) bnd (L n) (θ n) -
      SamplingFloor.error (OuterTrace.entropyM (Symbol.sea (Cooling.sea_meas me μ)) hα)
        bnd (L n) (θ n)) atTop (𝓝 0) := by
  refine (OuterTrace.cooling_entropyM_shift D op bnd smooth me null hα nonneg cool size ht).congr'
    (Eventually.of_forall fun n => ?_)
  unfold SamplingFloor.error
  ring

#print axioms sea_excess_eq_trace
#print axioms surface_average_eq_mean
#print axioms excess
#print axioms variance
#print axioms symmetric

end Lattice.SamplingCooling
