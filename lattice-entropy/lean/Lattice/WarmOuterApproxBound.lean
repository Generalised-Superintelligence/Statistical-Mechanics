module

public import Lattice.WarmOuterApproxTransfer

/-! The finite Taylor estimate passes to the exhausting relative trace. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology UnitAddTorus Polynomial
open scoped Classical Polynomial
open Lattice.Symbol
open Continuum.Renyi (entropy)
namespace Lattice.WarmOuterApprox

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

theorem halfTriple_sub (ha : Occupation a) (E U : Finset (d → ℤ)) (f g : ℝ → ℝ) :
    halfTriple ha E U (fun t => f t-g t) = halfTriple ha E U f-halfTriple ha E U g := by
  unfold halfTriple
  simp only [SiteTrace.trace_sub]
  ring

theorem pointwise_bound_of_finite (ha : Occupation a) {α : ℝ} (hα : 0 < α)
    (U : ℕ → Finset (d → ℤ)) (hU : OuterTrace.Exhausts U)
    (m : ℕ → Finset (d → ℤ) → ℝ)
    (hMono : ∀ k E, Tendsto (fun n => halfTriple ha E (U n) (fun t => t^k)) atTop (𝓝 (m k E)))
    (p : ℝ[X]) (E : Finset (d → ℤ)) {ε : ℝ}
    (hfinite : ∀ F : Finset (d → ℤ), E ⊆ F →
      |halfTriple ha E F (fun t => entropy α t-p.eval t)| ≤
        ε*halfTriple ha E F LayerTransfer.variance) :
    |OuterTrace.entropyM ha hα E-polynomialLimit m p E| ≤ ε*Surface.excess a E := by
  have hEnt : Tendsto (fun n => halfTriple ha E (U n) (entropy α)) atTop
      (𝓝 (OuterTrace.entropyM ha hα E)) := OuterTrace.entropyM_tendsto ha hα hU E
  have hVar : Tendsto (fun n => halfTriple ha E (U n) LayerTransfer.variance) atTop
      (𝓝 (Surface.excess a E)) := OuterVariance.variance_tendsto ha hU E
  apply le_of_tendsto_of_tendsto ((hEnt.sub (polynomial_tendsto ha U m hMono p E)).abs)
    (hVar.const_mul ε)
  filter_upwards [(Finset.eventually_all E).mpr (fun i _ => hU i)] with n hn
  change |halfTriple ha E (U n) (entropy α)-halfTriple ha E (U n) p.eval| ≤
    ε*halfTriple ha E (U n) LayerTransfer.variance
  rw [← halfTriple_sub]
  exact hfinite (U n) hn

#print axioms pointwise_bound_of_finite

end Lattice.WarmOuterApprox
