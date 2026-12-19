module

public import Lattice.CrossPolyWarm
public import Lattice.WarmFixed

/-! Symmetric Rényi mutual-information limit for polyhedral windows. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology UnitAddTorus Polynomial
open scoped Classical Pointwise Polynomial ContDiff BigOperators
open Continuum.Renyi (entropy)
open Lattice.Atoms (region vec)
open Lattice.ConvexSample (sites)
open Lattice.Rescale (areaInv)
open Lattice.Crystal Lattice.Symbol
open Lattice.WarmMeanApprox (normalizedMean)
open Lattice.WarmBoundary (FirstMoment PowerMoments)
open Lattice.WarmOuterApprox (halfTriple mean polynomialLimit)
open Lattice.WarmFixed (symmPower)
open Lattice.WarmOuterMean (exteriorExcess)
namespace Lattice.CrossPoly

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ} {D : Set (d → ℝ)}

theorem symm_polynomial_mean_limit (ha : Continuous a) (hm : WarmBoundary.PowerMoments a)
    (A : Cover (region D)) (op : IsOpen D) (bd : Bornology.IsBounded D)
    (m : ℕ → Finset (d → ℤ) → ℝ)
    (hMono : ∀ k, Tendsto (fun L : ℝ => mean bd L (m k)) atTop
      (𝓝 (B a (fun t => t^k) A))) (p : ℝ[X]) :
    Tendsto (fun L : ℝ => mean bd L (polynomialLimit m p)) atTop (𝓝 (B a p.eval A)) := by
  rw [B_polynomial ha hm p A (Atoms.opened op) (Atoms.bounded bd)]
  have h := tendsto_finsetSum p.support (fun k _ => (hMono k).const_mul (p.coeff k))
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  exact (WarmOuterApprox.mean_polynomial op bd hL m p).symm

theorem symm_limit_of_pointwise (ha : Occupation a) (hc : Continuous a)
    (hm : WarmBoundary.PowerMoments a)
    {u v : ℝ} (hu : 0 < u) (hv : v < 1) (hrange : ∀ t, a t ∈ Icc u v)
    {α : ℝ} (hα : 0 < α) (A : Cover (region D))
    (op : IsOpen D) (bd : Bornology.IsBounded D)
    (m : ℕ → Finset (d → ℤ) → ℝ)
    (hMono : ∀ k, Tendsto (fun L : ℝ => mean bd L (m k)) atTop
      (𝓝 (B a (fun t => t^k) A)))
    (hvar : Tendsto (fun L : ℝ => mean bd L (Surface.excess a)) atTop
      (𝓝 (B a LayerTransfer.variance A)))
    (hbound : ∀ ε > 0, ∀ p : ℝ[X],
      WarmJensen.TaylorBound (fun t => entropy α t-p.eval t)
        (deriv (fun t => entropy α t-p.eval t)) u v ε →
      ∀ E, |OuterTrace.entropyM ha hα E-polynomialLimit m p E| ≤ ε*Surface.excess a E) :
    Tendsto (fun L : ℝ => mean bd L (OuterTrace.entropyM ha hα)) atTop
      (𝓝 (B a (entropy α) A)) := by
  have hM : WarmBoundary.FirstMoment a := by simpa only [pow_one] using hm 1
  let C := |B a LayerTransfer.variance A|+1
  have hC : 0 < C := by unfold C; positivity
  have hbC : B a LayerTransfer.variance A < C := by
    unfold C
    linarith [le_abs_self (B a LayerTransfer.variance A)]
  rw [Metric.tendsto_nhds]
  intro ε he
  let δ := ε/(3*C)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδC : δ*C = ε/3 := by unfold δ; field_simp
  obtain ⟨p,_,ht,_,_⟩ := WarmApprox.entropy_approximation α hα hu hv hδ
  have hPoly := symm_polynomial_mean_limit hc hm A op bd m hMono p
  have hB := entropy_approx_bound hc hM hu hv hrange hδ.le ht A (Atoms.opened op) (Atoms.bounded bd)
  filter_upwards [eventually_gt_atTop (0:ℝ),hvar.eventually (gt_mem_nhds hbC),
    Metric.tendsto_nhds.mp hPoly (ε/3) (by positivity)] with L hL hV hp
  have hmean : |mean bd L (OuterTrace.entropyM ha hα)-mean bd L (polynomialLimit m p)| ≤ δ*C :=
    (WarmOuterApprox.mean_error_bound op bd hL _ _ _ (hbound δ hδ p ht)).trans
      (mul_le_mul_of_nonneg_left hV.le hδ.le)
  have hb : |B a p.eval A - B a (entropy α) A| ≤ δ*C := by
    rw [abs_sub_comm]
    exact hB.trans (mul_le_mul_of_nonneg_left hbC.le hδ.le)
  rw [Real.dist_eq] at hp ⊢
  calc
    _ ≤ |mean bd L (OuterTrace.entropyM ha hα)-mean bd L (polynomialLimit m p)| +
        |mean bd L (polynomialLimit m p)-B a p.eval A| +
        |B a p.eval A-B a (entropy α) A| := by
      have h₁ := abs_sub_le (mean bd L (OuterTrace.entropyM ha hα)) (mean bd L (polynomialLimit m p))
        (B a (entropy α) A)
      have h₂ := abs_sub_le (mean bd L (polynomialLimit m p)) (B a p.eval A)
        (B a (entropy α) A)
      linarith
    _ < ε := by linarith


variable (A : Cover (region D)) (ha : Occupation a) (hc : Continuous a) (hm : PowerMoments a)
    (op : IsOpen D) (bd : Bornology.IsBounded D) (regular : interior (closure (region D)) = region D)
include op regular

include hc hm in
theorem symm_limit (k : ℕ) :
    Tendsto (fun L : ℝ => mean bd L (symmPower ha k)) atTop (𝓝 (B a (fun t => t^k) A)) := by
  have h1 := power A ha hc hm op bd regular k
  have h2 := (exterior_monomial_limit op bd regular A ha
    (WarmCoefficient.first hm) k).2
  rw [monomial A ha hc hm op bd] at h2
  have h := (h1.add h2).div_const 2
  rw [show (B a (fun t => t^k) A + B a (fun t => t^k) A)/2 =
       B a (fun t => t^k) A by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  have hq := ShiftTrace.sites_integrable op bd hL (SiteTrace.excess ha (fun t => t^k))
  have hp := ShiftTrace.sites_integrable op bd hL (exteriorExcess a k)
  unfold mean normalizedMean ShiftTrace.mean symmPower
  rw [integral_div,integral_add hq hp]
  ring

theorem entropy_symmetric {e : UnitAddTorus d → ℝ} {μ T : ℝ}
    (he : ContDiff ℝ ∞ (e ∘ Angular.wrap)) (p : 0 < T) {α : ℝ} (hα : 0 < α) :
    let h := Cooling.valid (WarmMoment.measurable_of_smooth he) μ T
    Tendsto (fun L => areaInv d L * ShiftTrace.mean (OuterTrace.entropyM h hα) (sites bd L))
      atTop (𝓝 (B (Cooling.occupation e μ T) (entropy α) A)) := by
  intro h
  obtain ⟨c,m,u,v,hu,hv,r⟩ := WarmSmooth.thermal_data (μ:=μ) he p
  let U := InsertionLimit.exhaust (d → ℤ)
  have hU : OuterTrace.Exhausts U := fun i => InsertionLimit.exhaust_eventually i
  apply symm_limit_of_pointwise h c m hu hv r hα A op bd (symmPower h) (symm_limit A h c m op bd regular)
  · simpa only [WarmOuterApprox.interior_variance_mean h bd] using variance_limit A h c m op bd regular
  · intro ε _ p ht E
    exact WarmOuterApprox.entropy_pointwise_bound h hα U hU (symmPower h)
      (WarmFixed.exhaustion_limit h m U hU) r p ht E

end Lattice.CrossPoly
#print axioms Lattice.CrossPoly.entropy_symmetric
