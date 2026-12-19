module

public import Lattice.WarmBoundaryPolynomial
public import Lattice.WarmBoundaryApprox
public import Lattice.WarmWalkAverage
public import Lattice.WarmWalkLimit
public import Lattice.WarmWalkPair
public import Lattice.WarmMeanApprox

/-!
# The walk coefficient is the integrated thermal boundary functional
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology UnitAddTorus
open scoped Classical Pointwise Polynomial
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
namespace Lattice.WarmCoefficient

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}
    {D : Set (d → ℝ)} {S : Finset (Patch (region D))} (A : Partition S)
    (ha : Occupation a) (hc : Continuous a) (hm : PowerMoments a)

theorem first (h : PowerMoments a) : FirstMoment a := by
  simpa only [pow_one] using h 1

include ha hc hm

/-- Spitzer's permutation identity replaces a maximum by directional
widths. Factoring the walk at its intermediate displacement gives the
two Fourier coefficients in the mixed increment integral. -/
theorem monomial (n : ℕ) :
    -(∑' z, WarmWalk.surfaceTerm A a n z).re = B a (fun x => x^n) A := by
  have cap (k : d → ℤ) : |width (halfArea A) (vec k)| ≤
      (halfArea A).real univ * ‖vec k‖ := by
    rw [abs_of_nonneg (WarmBoundary.width_nonneg _ _)]
    exact WarmBoundary.width_le _ _
  rw [WarmBoundary.B_monomial hc hm n A]
  unfold WarmWalk.surfaceTerm
  rw [WarmWalkAverage.identity (first hm) A n,Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hk
  rw [(WarmWalkPair.factorization ha (first hm) k n lo hi
    (fun v => width (halfArea A) (vec v)) cap).1]
  rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.re_ofReal_mul]

variable (op : IsOpen D) (bd : Bornology.IsBounded D) (sm : Smooth (region D))
include op sm

theorem power (n : ℕ) :
    Tendsto (fun L => normalizedMean ha bd L (fun x => x^n)) atTop
      (𝓝 (B a (fun x => x^n) A)) := by
  rw [← monomial A ha hc hm n]
  exact (WarmWalk.monomial_limit_and_summability op bd sm A ha (first hm) n).2

omit hm sm in
theorem polynomial_mean {L : ℝ} (hL : 0 < L) (p : Polynomial ℝ) :
    normalizedMean ha bd L p.eval =
      ∑ n ∈ p.support, p.coeff n * normalizedMean ha bd L (fun x => x^n) := by
  have e : p.eval = fun t => ∑ n ∈ p.support, p.coeff n * t^n := by
    funext t
    rw [Polynomial.eval_eq_sum,Polynomial.sum_def]
  rw [e]
  suffices ∀ H : Finset ℕ,
      normalizedMean ha bd L (fun t => ∑ n ∈ H, p.coeff n * t^n) =
        ∑ n ∈ H, p.coeff n * normalizedMean ha bd L (fun x => x^n) from this p.support
  intro H
  induction H using Finset.induction_on with
  | empty =>
    simp [normalizedMean,ShiftTrace.mean,SiteTrace.excess,SiteTrace.trace]
  | @insert n H hn ih =>
    have ci (f : UnitAddTorus d → ℝ) (c : Continuous f) : Integrable f :=
      c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp only [Finset.sum_insert hn]
    rw [WarmMeanApprox.mean_add ha op bd hL
      (f:=fun x => p.coeff n * x^n) (g:=fun x => ∑ i ∈ H, p.coeff i * x^i)
      (ci _ (continuous_const.mul (hc.pow n)))
      (ci _ (continuous_finsetSum H (fun i _ => continuous_const.mul (hc.pow i)))),
      WarmMeanApprox.mean_const_mul ha bd L _ (fun x => x^n),ih]

theorem polynomial (p : Polynomial ℝ) :
    Tendsto (fun L => normalizedMean ha bd L p.eval) atTop (𝓝 (B a p.eval A)) := by
  rw [WarmBoundary.B_polynomial hc hm p A]
  have t := tendsto_finsetSum p.support (fun n _ => (power A ha hc hm op bd sm n).const_mul
    (p.coeff n))
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  exact (polynomial_mean ha hc op bd hL p).symm

theorem variance_limit :
    Tendsto (fun L => normalizedMean ha bd L variance) atTop (𝓝 (B a variance A)) := by
  let p : Polynomial ℝ := Polynomial.X * (1 - Polynomial.X)
  have e : p.eval = variance := by
    funext x
    simp [p]
    rfl
  rw [← e]
  exact polynomial A ha hc hm op bd sm p

theorem entropy_limit {u v : ℝ} (hu : 0 < u) (hv : v < 1) (hr : ∀ t, a t ∈ Icc u v)
    {α : ℝ} (p : 0 < α) :
    Tendsto (fun L => normalizedMean ha bd L (entropy α)) atTop
      (𝓝 (B a (entropy α) A)) := by
  exact WarmMeanApprox.entropy_limit ha op bd (L:=id) (eventually_gt_atTop (0:ℝ))
    hu hv hr α p (fun f => B a f A) (polynomial A ha hc hm op bd sm)
    (fun _ hε _ h => WarmBoundary.entropy_approx_bound hc (first hm) hu hv hr hε.le h A)

#print axioms monomial
#print axioms polynomial
#print axioms variance_limit
#print axioms entropy_limit

end Lattice.WarmCoefficient
