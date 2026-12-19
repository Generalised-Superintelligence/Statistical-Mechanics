module

public import Lattice.CrossPolyWarmBoundary
public import Lattice.WarmCoefficient

/-! Fixed-temperature entropy limit for a regular-open flat-boundary window. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology UnitAddTorus
open scoped Classical Pointwise Polynomial
open Continuum.Directions (width)
open Continuum.Renyi (entropy)
open Lattice.Atoms (region vec)
open Lattice.ConvexSample (sites)
open Lattice.Rescale (areaInv)
open Lattice.Crystal Lattice.Symbol
open Lattice.WarmMeanApprox (normalizedMean)
open Lattice.WarmBoundary (FirstMoment PowerMoments)
open Lattice.WarmCoefficient (first)
open Lattice.LayerTransfer (variance)
namespace Lattice.CrossPoly

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ} {D : Set (d → ℝ)}
    (A : Cover (region D)) (ha : Occupation a) (hc : Continuous a) (hm : PowerMoments a)
    (op : IsOpen D) (bd : Bornology.IsBounded D)
    (regular : interior (closure (region D)) = region D)

include ha hc hm op bd

theorem monomial (n : ℕ) :
    -(∑' z, surfaceTerm A a n z).re = B a (fun x => x^n) A := by
  let := halfArea_finite A (Atoms.opened op) (Atoms.bounded bd)
  have cap (k : d → ℤ) : |width (halfArea A) (vec k)| ≤
      (halfArea A).real univ * ‖vec k‖ := by
    rw [abs_of_nonneg (WarmBoundary.width_nonneg _ _)]
    exact WarmBoundary.width_le _ _
  rw [B_monomial hc hm n A (Atoms.opened op) (Atoms.bounded bd)]
  unfold surfaceTerm
  rw [identity (first hm) A (Atoms.opened op) (Atoms.bounded bd) n,Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hk
  rw [(WarmWalkPair.factorization ha (first hm) k n lo hi
    (fun v => width (halfArea A) (vec v)) cap).1]
  rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.re_ofReal_mul]

include regular

theorem power (n : ℕ) :
    Tendsto (fun L => normalizedMean ha bd L (fun x => x^n)) atTop
      (𝓝 (B a (fun x => x^n) A)) := by
  rw [← monomial A ha hc hm op bd n]
  exact (warm_monomial_limit op bd regular A ha (first hm) n).2

theorem polynomial (p : Polynomial ℝ) :
    Tendsto (fun L => normalizedMean ha bd L p.eval) atTop (𝓝 (B a p.eval A)) := by
  rw [B_polynomial hc hm p A (Atoms.opened op) (Atoms.bounded bd)]
  have t := tendsto_finsetSum p.support (fun n _ => (power A ha hc hm op bd regular n).const_mul
    (p.coeff n))
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  exact (WarmCoefficient.polynomial_mean ha hc op bd hL p).symm

theorem variance_limit :
    Tendsto (fun L => normalizedMean ha bd L variance) atTop (𝓝 (B a variance A)) := by
  let p : Polynomial ℝ := Polynomial.X * (1 - Polynomial.X)
  have e : p.eval = variance := by
    funext x
    simp [p]
    rfl
  rw [← e]
  exact polynomial A ha hc hm op bd regular p

theorem entropy_limit {u v : ℝ} (hu : 0 < u) (hv : v < 1) (hr : ∀ t, a t ∈ Icc u v)
    {α : ℝ} (p : 0 < α) :
    Tendsto (fun L => normalizedMean ha bd L (entropy α)) atTop
      (𝓝 (B a (entropy α) A)) := by
  exact WarmMeanApprox.entropy_limit ha op bd (L:=id) (eventually_gt_atTop (0:ℝ))
    hu hv hr α p (fun f => B a f A) (polynomial A ha hc hm op bd regular)
    (fun _ hε _ h => entropy_approx_bound hc (first hm) hu hv hr hε.le h A (Atoms.opened op) (Atoms.bounded bd))

end Lattice.CrossPoly
#print axioms Lattice.CrossPoly.entropy_limit
