module

public import Lattice.DiscrepancyBounds
public import Lattice.SamplingCooling
public import Lattice.OuterPuritySea
public import Lattice.SamplingDefectSmooth

/-!
# The entropy comparison for every sequence of cooling samples
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped Classical Pointwise
open Lattice.Crystal Lattice.ConvexSample Lattice.Rescale Lattice.Atoms Lattice.Symbol
open Lattice.SamplingFloor (error)
open Lattice.DiscrepancyBounds (Bounds)
open Continuum.Directions (Sphere width)
open Continuum.Renyi (entropy)
namespace Lattice.EntropySampling

variable {d : Type*} [Fintype d]

/-- Either the entropy after subtracting its bulk or the symmetric
quantity obtained by adjoining the exterior trace change. -/
def Observable {a : UnitAddTorus d → ℝ} (ha : Occupation a)
    {α : ℝ} (p : 0 < α) (q : Finset (d → ℤ) → ℝ) : Prop :=
  q = SiteTrace.excess ha (entropy α) ∨ q = OuterTrace.entropyM ha p

/-- The sampling error of either observable agrees with the error of
the filled projector in the limit, even if the choice changes with n. -/
theorem cooling (D : Set (d → ℝ)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (smooth : Continuum.GraphWindow.Smooth (region D))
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
  have a := SamplingCooling.excess D op bnd smooth size ht me null nonneg cool
    (TraceLimit.entropy_AC p) (TraceLimit.entropy_zeroBoundary p)
  have b := SamplingCooling.symmetric D op bnd smooth size ht me null nonneg cool p
  rw [OuterPurity.entropyM_eq (Cooling.sea_meas me μ) p] at b
  rw [Metric.tendsto_nhds] at a b ⊢
  intro ε h
  filter_upwards [a ε h,b ε h] with n u v
  rcases Q n with t|t
  · rw [t]; exact u
  · rw [t]; exact v

theorem bounds (D : Set (d → ℝ)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (smooth : Continuum.GraphWindow.Smooth (region D))
    {L : ℕ → ℝ} (large : Tendsto L atTop atTop) (size : ∀ n, 1 ≤ L n)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell)
    {e : UnitAddTorus d → ℝ} {μ : ℝ} (me : Measurable e)
    (null : volume {t | e t = μ} = 0)
    {T : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ T n) (cool : Tendsto T atTop (𝓝 0))
    {α : ℝ} (p : 0 < α) {q : ℕ → Finset (d → ℤ) → ℝ}
    (Q : ∀ n, Observable (Cooling.valid me μ (T n)) p (q n)) :
    Bounds (fun n => error (q n) bnd (L n) (θ n))
      (fun n => areaInv d (L n) *
        (Surface.excess (Cooling.occupation e μ (T n)) (sites bnd (L n) (θ n)) -
          Surface.average (Cooling.occupation e μ (T n)) (sites bnd (L n)))) :=
  DiscrepancyBounds.transfer
    (DiscrepancyBounds.filled op bnd smooth (Cooling.sea_meas me μ) p large ht)
    (cooling D op bnd smooth size ht me null nonneg cool p Q)
    (SamplingCooling.variance D op bnd smooth size ht me null nonneg cool)

/-- No regularity or nondegeneracy of the dispersion is required away
from the assumption that the threshold has volume zero. -/
theorem variance_iff (D : Set (d → ℝ)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (smooth : Continuum.GraphWindow.Smooth (region D))
    {L : ℕ → ℝ} (large : Tendsto L atTop atTop) (size : ∀ n, 1 ≤ L n)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell)
    {e : UnitAddTorus d → ℝ} {μ : ℝ} (me : Measurable e)
    (null : volume {t | e t = μ} = 0)
    {T : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ T n) (cool : Tendsto T atTop (𝓝 0))
    {α : ℝ} (p : 0 < α) {q : ℕ → Finset (d → ℤ) → ℝ}
    (Q : ∀ n, Observable (Cooling.valid me μ (T n)) p (q n)) :
    Tendsto (fun n => error (q n) bnd (L n) (θ n)) atTop (𝓝 0) ↔
      Tendsto (fun n => areaInv d (L n) *
        (Surface.excess (Cooling.occupation e μ (T n)) (sites bnd (L n) (θ n)) -
          Surface.average (Cooling.occupation e μ (T n)) (sites bnd (L n)))) atTop (𝓝 0) :=
  DiscrepancyBounds.vanishing (bounds D op bnd smooth large size ht me null nonneg cool p Q)

#print axioms bounds
#print axioms variance_iff

variable [Nonempty d]

/-- Projected widths are identified intrinsically by the derivative
of the loss of volume under translations. -/
theorem criterion_of_width (D : Set (d → ℝ)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (smooth : Continuum.GraphWindow.Smooth (region D))
    {L : ℕ → ℝ} (large : Tendsto L atTop atTop) (size : ∀ n, 1 ≤ L n)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell)
    {e : UnitAddTorus d → ℝ} {μ : ℝ} (me : Measurable e)
    (null : volume {t | e t = μ} = 0)
    {T : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ T n) (cool : Tendsto T atTop (𝓝 0))
    {α : ℝ} (p : 0 < α) {q : ℕ → Finset (d → ℤ) → ℝ}
    (Q : ∀ n, Observable (Cooling.valid me μ (T n)) p (q n))
    (σ : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure σ]
    (K : ℝ) (hK : ∀ x : EuclideanSpace ℝ d,
        |Continuum.Dilation.loss volume (region D) x - width σ x| ≤ K * ‖x‖ ^ 2) :
    Tendsto (fun n => error (q n) bnd (L n) (θ n)) atTop (𝓝 0) ↔
     ∀ h, coeff (filled (Cooling.seaSet e μ)) h ≠ 0 →
       Tendsto (fun n => areaInv d (L n) * (crossings (sites bnd (L n) (θ n)) h : ℝ))
         atTop (𝓝 (width σ (vec h))) := by
  obtain ⟨_,hC⟩ := TubeCounting.smooth_bound D op bnd smooth
  rw [variance_iff D op bnd smooth large size ht me null nonneg cool p Q]
  have g := Cooling.criterion (fun n => L n • D)
    (fun n => (op.smul₀ (zero_lt_one.trans_le (size n)).ne').measurableSet)
    (fun n => (bnd.smul₀ (L n)).measure_lt_top)
    (fun n => sites bnd (L n)) (fun n => sampled bnd (L n))
    me null nonneg cool (fun n => areaInv d (L n))
    (fun n => by unfold areaInv; positivity [zero_lt_one.trans_le (size n)]) θ
    (fun h => width σ (vec h))
    (fun n h => hC (L n) (size n) (θ n) (ht n) h)
    (TubeCounting.continuum_ray D op σ K hK large)
  simpa only [Sampling.weight, ne_eq, Complex.normSq_eq_zero] using g

/-- For every smooth window, one measure of directions works simultaneously
for every dispersion, order, sequence of shifts and rate of cooling. -/
theorem criterion (D : Set (d → ℝ)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (smooth : Continuum.GraphWindow.Smooth (region D)) :
    ∃ σ : Measure (Sphere (EuclideanSpace ℝ d)), IsFiniteMeasure σ ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ x : EuclideanSpace ℝ d,
        |Continuum.Dilation.loss volume (region D) x - width σ x| ≤ K * ‖x‖ ^ 2) ∧
      ∀ {L : ℕ → ℝ}, Tendsto L atTop atTop → (∀ n, 1 ≤ L n) →
      ∀ {θ : ℕ → d → ℝ}, (∀ n, θ n ∈ unitCell) →
      ∀ {e : UnitAddTorus d → ℝ} {μ : ℝ} (me : Measurable e), volume {t | e t = μ} = 0 →
      ∀ {T : ℕ → ℝ}, (∀ n, 0 ≤ T n) → Tendsto T atTop (𝓝 0) →
      ∀ {α : ℝ} (p : 0 < α) {q : ℕ → Finset (d → ℤ) → ℝ},
        (∀ n, Observable (Cooling.valid me μ (T n)) p (q n)) →
        (Tendsto (fun n => error (q n) bnd (L n) (θ n)) atTop (𝓝 0) ↔
         ∀ h, coeff (filled (Cooling.seaSet e μ)) h ≠ 0 →
       Tendsto (fun n => areaInv d (L n) * (crossings (sites bnd (L n) (θ n)) h : ℝ))
         atTop (𝓝 (width σ (vec h)))) := by
  obtain ⟨σ,f,K,k,w⟩ := TubeCounting.smooth_width D op bnd smooth
  let _ : IsFiniteMeasure σ := f
  refine ⟨σ,f,⟨K,k,w⟩,?_⟩
  intro L large size θ ht e μ me null T nonneg cool α p q Q
  exact criterion_of_width D op bnd smooth large size ht me null nonneg cool p Q σ K w

#print axioms criterion

/-- The coefficient of the variance defect is exactly one. Every limit
of the entropy discrepancy is bounded below by that defect. -/
theorem extra_cost (D : Set (d → ℝ)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (smooth : Continuum.GraphWindow.Smooth (region D))
    {L : ℕ → ℝ} (large : Tendsto L atTop atTop) (size : ∀ n, 1 ≤ L n)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell)
    {e : UnitAddTorus d → ℝ} {μ : ℝ} (me : Measurable e)
    (null : volume {t | e t = μ} = 0)
    {T : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ T n) (cool : Tendsto T atTop (𝓝 0))
    {α : ℝ} (p : 0 < α) {q : ℕ → Finset (d → ℤ) → ℝ}
    (Q : ∀ n, Observable (Cooling.valid me μ (T n)) p (q n))
    (σ : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure σ]
    (K : ℝ) (hK : ∀ x : EuclideanSpace ℝ d,
        |Continuum.Dilation.loss volume (region D) x - width σ x| ≤ K * ‖x‖ ^ 2)
    (E : (d → ℤ) → ℝ)
    (count : ∀ h, Tendsto (fun n => areaInv d (L n) * (crossings (sites bnd (L n) (θ n)) h : ℝ))
      atTop (𝓝 (width σ (vec h) + E h)))
    {R : ℝ} (converges : Tendsto (fun n => error (q n) bnd (L n) (θ n)) atTop (𝓝 R)) :
    (∀ h, 0 ≤ E h) ∧
    Summable (fun h => Sampling.weight (coeff (filled (Cooling.seaSet e μ))) h * E h) ∧
    Tendsto (fun n => areaInv d (L n) *
        (Surface.excess (Cooling.occupation e μ (T n)) (sites bnd (L n) (θ n)) -
          Surface.average (Cooling.occupation e μ (T n)) (sites bnd (L n)))) atTop
      (𝓝 (∑' h, Sampling.weight (coeff (filled (Cooling.seaSet e μ))) h * E h)) ∧
    (∑' h, Sampling.weight (coeff (filled (Cooling.seaSet e μ))) h * E h) ≤ R := by
  obtain ⟨pos,summ,v⟩ := SamplingDefect.smooth_cooling_limit D op bnd smooth σ K hK
    large size ht me null nonneg cool E count
  exact ⟨pos,summ,v,(DiscrepancyBounds.limits
    (bounds D op bnd smooth large size ht me null nonneg cool p Q) converges v).2⟩

#print axioms extra_cost

end Lattice.EntropySampling
