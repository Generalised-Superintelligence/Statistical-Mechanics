module

public import Lattice.WarmBoundaryPolynomial
public import Lattice.WarmMeanApprox
public import Lattice.OuterTrace
public import Lattice.OuterVariance

/-! Polynomial limits of the symmetric finite-window trace. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology UnitAddTorus Polynomial
open scoped Classical Polynomial BigOperators
open Lattice.Symbol Lattice.Crystal Lattice.ConvexSample Lattice.Rescale
open Continuum.GraphWindow Continuum.GraphWeights
namespace Lattice.WarmOuterApprox

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ} {D : Set (d → ℝ)}
  {S : Finset (Patch (Lattice.Atoms.region D))}

def halfTriple (ha : Occupation a) (E U : Finset (d → ℤ)) (f : ℝ → ℝ) : ℝ :=
  (SiteTrace.trace ha f E + SiteTrace.trace ha f (U \ E) - SiteTrace.trace ha f U)/2

def polynomialLimit (m : ℕ → Finset (d → ℤ) → ℝ) (p : ℝ[X])
    (E : Finset (d → ℤ)) : ℝ :=
  ∑ k ∈ p.support, p.coeff k * m k E

def mean (bd : Bornology.IsBounded D) (L : ℝ) (q : Finset (d → ℤ) → ℝ) : ℝ :=
  areaInv d L * ShiftTrace.mean q (sites bd L)

theorem trace_poly_sum (ha : Occupation a) (p : ℝ[X]) (E : Finset (d → ℤ)) :
    SiteTrace.trace ha p.eval E =
      ∑ k ∈ p.support, p.coeff k * SiteTrace.trace ha (fun t => t^k) E := by
  unfold SiteTrace.trace
  simp_rw [Polynomial.eval_eq_sum,Polynomial.sum_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun k _ => (Finset.mul_sum _ _ _).symm)

theorem halfTriple_polynomial (ha : Occupation a) (E U : Finset (d → ℤ)) (p : ℝ[X]) :
    halfTriple ha E U p.eval =
      ∑ k ∈ p.support, p.coeff k * halfTriple ha E U (fun t => t^k) := by
  unfold halfTriple
  simp_rw [trace_poly_sum]
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem polynomial_tendsto (ha : Occupation a) (U : ℕ → Finset (d → ℤ))
    (m : ℕ → Finset (d → ℤ) → ℝ)
    (hMono : ∀ k E, Tendsto (fun n => halfTriple ha E (U n) (fun t => t^k)) atTop (𝓝 (m k E)))
    (p : ℝ[X]) (E : Finset (d → ℤ)) :
    Tendsto (fun n => halfTriple ha E (U n) p.eval) atTop (𝓝 (polynomialLimit m p E)) := by
  simp only [halfTriple_polynomial,polynomialLimit]
  exact tendsto_finsetSum _ (fun k _ => (hMono k E).const_mul _)

theorem mean_polynomial (op : IsOpen D) (bd : Bornology.IsBounded D)
    {L : ℝ} (hL : 0 < L) (m : ℕ → Finset (d → ℤ) → ℝ) (p : ℝ[X]) :
    mean bd L (polynomialLimit m p) = ∑ k ∈ p.support, p.coeff k * mean bd L (m k) := by
  unfold mean ShiftTrace.mean polynomialLimit
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul]
    ring
  · intro k _
    exact (ShiftTrace.sites_integrable op bd hL (m k)).const_mul _

/-- Limits for every monomial symmetric trace determine the mean
of every real polynomial. -/
theorem polynomial_mean_limit (ha : Continuous a) (hm : WarmBoundary.PowerMoments a)
    (A : Partition S) (op : IsOpen D) (bd : Bornology.IsBounded D)
    (m : ℕ → Finset (d → ℤ) → ℝ)
    (hMono : ∀ k, Tendsto (fun L : ℝ => mean bd L (m k)) atTop
      (𝓝 (WarmBoundary.B a (fun t => t^k) A))) (p : ℝ[X]) :
    Tendsto (fun L : ℝ => mean bd L (polynomialLimit m p)) atTop (𝓝 (WarmBoundary.B a p.eval A)) := by
  rw [WarmBoundary.B_polynomial ha hm p A]
  have h := tendsto_finsetSum p.support (fun k _ => (hMono k).const_mul (p.coeff k))
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  exact (mean_polynomial op bd hL m p).symm

#print axioms polynomial_tendsto
#print axioms polynomial_mean_limit

end Lattice.WarmOuterApprox
