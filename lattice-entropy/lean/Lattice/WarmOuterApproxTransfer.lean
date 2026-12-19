module

public import Lattice.WarmOuterApproxPolynomial
public import Lattice.WarmBoundaryApprox

/-! Transfer of symmetric polynomial mean limits by a variance-controlled
pointwise approximation estimate. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology UnitAddTorus Polynomial
open scoped Classical Polynomial BigOperators
open Lattice.Symbol Lattice.Crystal Lattice.ConvexSample Lattice.Rescale
open Continuum.GraphWindow Continuum.GraphWeights
open Continuum.Renyi (entropy)
namespace Lattice.WarmOuterApprox

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ} {D : Set (d → ℝ)}
  {S : Finset (Patch (Lattice.Atoms.region D))}

theorem mean_error_bound (op : IsOpen D) (bd : Bornology.IsBounded D)
    {L : ℝ} (hL : 0 < L) (q p v : Finset (d → ℤ) → ℝ) {ε : ℝ}
    (h : ∀ E, |q E-p E| ≤ ε*v E) :
    |mean bd L q - mean bd L p| ≤ ε*mean bd L v := by
  let E := sites bd L
  have hq := ShiftTrace.sites_integrable op bd hL q
  have hp := ShiftTrace.sites_integrable op bd hL p
  have hv := ShiftTrace.sites_integrable op bd hL v
  have harea : 0 ≤ areaInv d L := by unfold areaInv; positivity
  have hb : |ShiftTrace.mean q E - ShiftTrace.mean p E| ≤ ε*ShiftTrace.mean v E := by
    unfold ShiftTrace.mean
    rw [← integral_sub hq hp]
    calc
      _ ≤ ∫ θ in unitCell, |q (E θ)-p (E θ)| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume.restrict unitCell)
          (fun θ => q (E θ)-p (E θ))
      _ ≤ ∫ θ in unitCell, ε*v (E θ) :=
        integral_mono (hq.sub hp).abs (hv.const_mul ε) (fun θ => h (E θ))
      _ = _ := integral_const_mul _ _
  unfold mean
  rw [← mul_sub,abs_mul,abs_of_nonneg harea]
  exact (mul_le_mul_of_nonneg_left hb harea).trans_eq (by ring)

/-- The variance limit and a pointwise Taylor bound suffice to pass
from polynomial mean limits to the fixed-temperature Rényi entropy. -/
theorem entropy_limit_of_pointwise (ha : Occupation a) (hc : Continuous a)
    (hm : WarmBoundary.PowerMoments a)
    {u v : ℝ} (hu : 0 < u) (hv : v < 1) (hrange : ∀ t, a t ∈ Icc u v)
    {α : ℝ} (hα : 0 < α) (A : Partition S)
    (op : IsOpen D) (bd : Bornology.IsBounded D)
    (m : ℕ → Finset (d → ℤ) → ℝ)
    (hMono : ∀ k, Tendsto (fun L : ℝ => mean bd L (m k)) atTop
      (𝓝 (WarmBoundary.B a (fun t => t^k) A)))
    (hvar : Tendsto (fun L : ℝ => mean bd L (Surface.excess a)) atTop
      (𝓝 (WarmBoundary.B a LayerTransfer.variance A)))
    (hbound : ∀ ε > 0, ∀ p : ℝ[X],
      WarmJensen.TaylorBound (fun t => entropy α t-p.eval t)
        (deriv (fun t => entropy α t-p.eval t)) u v ε →
      ∀ E, |OuterTrace.entropyM ha hα E-polynomialLimit m p E| ≤ ε*Surface.excess a E) :
    Tendsto (fun L : ℝ => mean bd L (OuterTrace.entropyM ha hα)) atTop
      (𝓝 (WarmBoundary.B a (entropy α) A)) := by
  have hM : WarmBoundary.FirstMoment a := by simpa only [pow_one] using hm 1
  let C := |WarmBoundary.B a LayerTransfer.variance A|+1
  have hC : 0 < C := by unfold C; positivity
  have hbC : WarmBoundary.B a LayerTransfer.variance A < C := by
    unfold C
    linarith [le_abs_self (WarmBoundary.B a LayerTransfer.variance A)]
  rw [Metric.tendsto_nhds]
  intro ε he
  let δ := ε/(3*C)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδC : δ*C = ε/3 := by unfold δ; field_simp
  obtain ⟨p,_,ht,_,_⟩ := WarmApprox.entropy_approximation α hα hu hv hδ
  have hPoly := polynomial_mean_limit hc hm A op bd m hMono p
  have hB := WarmBoundary.entropy_approx_bound hc hM hu hv hrange hδ.le ht A
  filter_upwards [eventually_gt_atTop (0:ℝ),hvar.eventually (gt_mem_nhds hbC),
    Metric.tendsto_nhds.mp hPoly (ε/3) (by positivity)] with L hL hV hp
  have hmean : |mean bd L (OuterTrace.entropyM ha hα)-mean bd L (polynomialLimit m p)| ≤ δ*C :=
    (mean_error_bound op bd hL _ _ _ (hbound δ hδ p ht)).trans
      (mul_le_mul_of_nonneg_left hV.le hδ.le)
  have hb : |WarmBoundary.B a p.eval A - WarmBoundary.B a (entropy α) A| ≤ δ*C := by
    rw [abs_sub_comm]
    exact hB.trans (mul_le_mul_of_nonneg_left hbC.le hδ.le)
  rw [Real.dist_eq] at hp ⊢
  calc
    _ ≤ |mean bd L (OuterTrace.entropyM ha hα)-mean bd L (polynomialLimit m p)| +
        |mean bd L (polynomialLimit m p)-WarmBoundary.B a p.eval A| +
        |WarmBoundary.B a p.eval A-WarmBoundary.B a (entropy α) A| := by
      have h₁ := abs_sub_le (mean bd L (OuterTrace.entropyM ha hα)) (mean bd L (polynomialLimit m p))
        (WarmBoundary.B a (entropy α) A)
      have h₂ := abs_sub_le (mean bd L (polynomialLimit m p)) (WarmBoundary.B a p.eval A)
        (WarmBoundary.B a (entropy α) A)
      linarith
    _ < ε := by linarith

/-- The familiar interior excess-variance mean equals the variance
mean needed by the symmetric trace transfer. -/
theorem interior_variance_mean (ha : Occupation a) (bd : Bornology.IsBounded D) (L : ℝ) :
    WarmMeanApprox.normalizedMean ha bd L LayerTransfer.variance = mean bd L (Surface.excess a) := by
  unfold WarmMeanApprox.normalizedMean mean
  congr 1
  congr 1
  funext E
  exact SiteTrace.excess_variance ha E

#print axioms entropy_limit_of_pointwise

end Lattice.WarmOuterApprox
