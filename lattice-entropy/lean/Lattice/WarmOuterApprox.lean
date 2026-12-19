module

public import Lattice.WarmOuterApproxBound
public import Lattice.WarmSplitJensen

/-! Extending the symmetric monomial mean limits to Rényi entropy
by the finite split Jensen estimate and the boundary Taylor estimate. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology UnitAddTorus Polynomial
open scoped Classical Polynomial
open Lattice.Symbol Lattice.Rescale Lattice.ConvexSample
open Continuum.GraphWindow Continuum.GraphWeights
open Continuum.Renyi (entropy)
namespace Lattice.WarmOuterApprox

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ} {D : Set (d → ℝ)}
  {S : Finset (Patch (Lattice.Atoms.region D))}

theorem halfTriple_eq (ha : Occupation a) (E F : Finset (d → ℤ)) (f : ℝ → ℝ) :
    halfTriple ha E F f = WarmSplitJensen.triple ha E F f/2 := rfl

theorem halfTriple_taylor (ha : Occupation a) (E F : Finset (d → ℤ)) (hEF : E ⊆ F)
    {u v ε : ℝ} (hr : ∀ t, a t ∈ Icc u v) {f df : ℝ → ℝ}
    (ht : WarmJensen.TaylorBound f df u v ε) :
    |halfTriple ha E F f| ≤ ε*halfTriple ha E F LayerTransfer.variance := by
  have h := WarmSplitJensen.bound ha E F hEF hr ht
  simp only [halfTriple_eq,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem entropy_pointwise_bound (ha : Occupation a) {α : ℝ} (hα : 0 < α)
    (U : ℕ → Finset (d → ℤ)) (hU : OuterTrace.Exhausts U)
    (m : ℕ → Finset (d → ℤ) → ℝ)
    (hMono : ∀ k E, Tendsto (fun n => halfTriple ha E (U n) (fun t => t^k)) atTop (𝓝 (m k E)))
    {u v ε : ℝ} (hr : ∀ t, a t ∈ Icc u v)
    (p : ℝ[X]) (ht : WarmJensen.TaylorBound (fun t => entropy α t-p.eval t)
      (deriv (fun t => entropy α t-p.eval t)) u v ε) (E : Finset (d → ℤ)) :
    |OuterTrace.entropyM ha hα E-polynomialLimit m p E| ≤ ε*Surface.excess a E :=
  pointwise_bound_of_finite ha hα U hU m hMono p E (fun F hEF => halfTriple_taylor ha E F hEF hr ht)

/-- The symmetric entropy mean inherits the explicit boundary limit
from monomial finite-triple limits and the interior excess variance. -/
theorem entropy_limit (ha : Occupation a) (hc : Continuous a) (hm : WarmBoundary.PowerMoments a)
    {u v : ℝ} (hu : 0 < u) (hv : v < 1) (hrange : ∀ t, a t ∈ Icc u v)
    {α : ℝ} (hα : 0 < α) (A : Partition S)
    (op : IsOpen D) (bd : Bornology.IsBounded D)
    (U : ℕ → Finset (d → ℤ)) (hU : OuterTrace.Exhausts U)
    (m : ℕ → Finset (d → ℤ) → ℝ)
    (hMono : ∀ k E, Tendsto (fun n => halfTriple ha E (U n) (fun t => t^k)) atTop (𝓝 (m k E)))
    (hMean : ∀ k, Tendsto (fun L : ℝ => mean bd L (m k)) atTop
      (𝓝 (WarmBoundary.B a (fun t => t^k) A)))
    (hvarInterior : Tendsto (fun L : ℝ =>
      WarmMeanApprox.normalizedMean ha bd L LayerTransfer.variance) atTop
      (𝓝 (WarmBoundary.B a LayerTransfer.variance A))) :
    Tendsto (fun L : ℝ => areaInv d L * ShiftTrace.mean (OuterTrace.entropyM ha hα) (sites bd L))
      atTop (𝓝 (WarmBoundary.B a (entropy α) A)) := by
  change Tendsto (fun L : ℝ => mean bd L (OuterTrace.entropyM ha hα)) atTop
    (𝓝 (WarmBoundary.B a (entropy α) A))
  apply entropy_limit_of_pointwise ha hc hm hu hv hrange hα A op bd m hMean
  · simpa only [interior_variance_mean ha bd] using hvarInterior
  · intro ε _ p ht E
    exact entropy_pointwise_bound ha hα U hU m hMono hrange p ht E

#print axioms entropy_limit

end Lattice.WarmOuterApprox
