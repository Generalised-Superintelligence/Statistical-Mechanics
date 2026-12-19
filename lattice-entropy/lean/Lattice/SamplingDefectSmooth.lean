module

public import Lattice.SamplingDefect
public import Lattice.TubeCounting

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical Pointwise RealInnerProductSpace
open Lattice.Crystal Lattice.Sampling Lattice.Atoms
open Lattice.Rescale Lattice.ConvexSample Lattice.Symbol Lattice.TubeCounting
open Continuum.Directions

namespace Lattice.SamplingDefect

variable {d : Type*} [Fintype d] [Nonempty d]

/-- At any fixed displacement, every existing sampling limit is at least
the intrinsic directional width of a smooth bounded open region. -/
theorem smooth_directional_nonneg (D : Set (d → ℝ)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (smooth : Continuum.GraphWindow.Smooth (region D))
    (σ : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure σ]
    (K : ℝ) (hK : ∀ x : EuclideanSpace ℝ d,
      |Continuum.Dilation.loss volume (region D) x - width σ x| ≤ K * ‖x‖ ^ 2)
    {L : ℕ → ℝ} (large : Tendsto L atTop atTop) (size : ∀ n, 1 ≤ L n)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell)
    (h : d → ℤ) {E : ℝ}
    (count : Tendsto (fun n ↦ areaInv d (L n) * (crossings (sites bnd (L n) (θ n)) h : ℝ))
      atTop (𝓝 (width σ (vec h) + E))) : 0 ≤ E := by
  obtain ⟨C, hC⟩ := smooth_bound D op bnd smooth
  exact directional_nonneg (fun n ↦ L n • D) (fun n ↦ sites bnd (L n) (θ n))
    (fun n ↦ areaInv d (L n)) (fun n ↦ by unfold areaInv; positivity [zero_lt_one.trans_le (size n)]) h
    (fun n v ↦ hC (L n) (size n) (θ n) (ht n) v)
    (continuum_ray D op σ K hK large h) count

/-- The surface-order discrepancy between a deterministic sample and its
shift mean equals the Fourier-weighted excess of directional count limits
over the intrinsic continuum widths. No convergence rate of the cooling
relative to the sampling scale is required. -/
theorem smooth_cooling_limit (D : Set (d → ℝ)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (smooth : Continuum.GraphWindow.Smooth (region D))
    (σ : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure σ]
    (K : ℝ) (hK : ∀ x : EuclideanSpace ℝ d,
      |Continuum.Dilation.loss volume (region D) x - width σ x| ≤ K * ‖x‖ ^ 2)
    {L : ℕ → ℝ} (large : Tendsto L atTop atTop) (size : ∀ n, 1 ≤ L n)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell)
    {e : UnitAddTorus d → ℝ} {μ : ℝ} (me : Measurable e) (null : volume {t | e t = μ} = 0)
    {T : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ T n) (cool : Tendsto T atTop (𝓝 0))
    (E : (d → ℤ) → ℝ)
    (count : ∀ h, Tendsto (fun n ↦ areaInv d (L n) * (crossings (sites bnd (L n) (θ n)) h : ℝ))
      atTop (𝓝 (width σ (vec h) + E h))) :
    (∀ h, 0 ≤ E h) ∧ Summable (fun h ↦ weight (coeff (filled (Cooling.seaSet e μ))) h * E h) ∧
    Tendsto (fun n ↦ areaInv d (L n) *
      (Surface.excess (Cooling.occupation e μ (T n)) (sites bnd (L n) (θ n)) -
       Surface.average (Cooling.occupation e μ (T n)) (sites bnd (L n)))) atTop
      (𝓝 (∑' h, weight (coeff (filled (Cooling.seaSet e μ))) h * E h)) := by
  obtain ⟨C, hC⟩ := smooth_bound D op bnd smooth
  exact cooling_limit (fun n ↦ L n • D)
    (fun n ↦ (op.smul₀ (zero_lt_one.trans_le (size n)).ne').measurableSet)
    (fun n ↦ (bnd.smul₀ (L n)).measure_lt_top)
    (fun n ↦ sites bnd (L n)) (fun n ↦ sampled bnd (L n))
    me null nonneg cool (fun n ↦ areaInv d (L n))
    (fun n ↦ by unfold areaInv; positivity [zero_lt_one.trans_le (size n)]) θ
    (fun h ↦ width σ (vec h)) E
    (fun n h ↦ hC (L n) (size n) (θ n) (ht n) h)
    (continuum_ray D op σ K hK large) count

end Lattice.SamplingDefect
