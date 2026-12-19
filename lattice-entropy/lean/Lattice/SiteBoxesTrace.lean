module

public import Lattice.SiteBoxes
public import Lattice.SiteTraceMatrix

/-!
# Vanishing normalized trace for a projection occupation

A continuous test that vanishes at zero and one is bounded by an
arbitrarily small constant plus a multiple of the variance polynomial.
The normalized variance itself vanishes on Følner boxes by dominated
convergence of the squared hopping coefficients.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology UnitAddTorus Finset
open scoped Classical Lattice.Symbol
open Lattice.Symbol
open Lattice.FejerSymbol (box)
namespace Lattice.SiteBoxes

variable {d : Type*} [Fintype d]

theorem variance_limit {E : Set (UnitAddTorus d)} (m : MeasurableSet E) :
    Tendsto (fun n : ℕ =>
      SiteTrace.trace (sea m) (fun x => x*(1-x)) (box d n) / ((box d n).card:ℝ))
      atTop (𝓝 0) := by
  have hs : Summable (Sampling.weight (coeff (filled E))) := (projection m).summable
  have hlim : Tendsto (fun n : ℕ =>
      ∑' h, Sampling.weight (coeff (filled E)) h * ratio n h) atTop (𝓝 0) := by
    have hmaj (n : ℕ) (h : d → ℤ) :
        ‖Sampling.weight (coeff (filled E)) h * ratio n h‖ ≤
          Sampling.weight (coeff (filled E)) h := by
      have hp : 0 ≤ Sampling.weight (coeff (filled E)) h := Complex.normSq_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (ratio_bounds n h).1)]
      exact mul_le_of_le_one_right hp (ratio_bounds n h).2
    have hc (h : d → ℤ) :
        Tendsto (fun n : ℕ => Sampling.weight (coeff (filled E)) h * ratio n h) atTop (𝓝 0) := by
      simpa [ratio] using (crossing_limit h).const_mul (Sampling.weight (coeff (filled E)) h)
    simpa using tendsto_tsum_of_dominated_convergence
      (g := fun _ : d → ℤ => (0:ℝ)) hs hc (Eventually.of_forall hmaj)
  refine hlim.congr fun n => ?_
  rw [SiteTrace.trace_variance, zero_variance m, div_eq_mul_inv, ← tsum_mul_right]
  apply tsum_congr
  intro h
  unfold ratio
  ring

private lemma continuous_endpoint_bound {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (h0 : f 0 = 0) (h1 : f 1 = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ ε+C*(x*(1-x)) := by
  obtain ⟨δ0,hδ0,p0⟩ := Metric.continuousWithinAt_iff.mp
    (hf 0 (by simp)) ε he
  obtain ⟨δ1,hδ1,p1⟩ := Metric.continuousWithinAt_iff.mp
    (hf 1 (by simp)) ε he
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  let C := max M 0 / (δ0*δ1)
  have hC : 0 ≤ C := div_nonneg (le_max_right _ _) (mul_nonneg hδ0.le hδ1.le)
  refine ⟨C,hC,fun x hx => ?_⟩
  have hprod : 0 ≤ x*(1-x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  by_cases hx0 : x < δ0
  · have j := p0 hx (by simpa [Real.dist_eq,abs_of_nonneg hx.1] using hx0)
    rw [Real.dist_eq,h0,sub_zero] at j
    exact j.le.trans (le_add_of_nonneg_right (mul_nonneg hC hprod))
  by_cases hx1 : 1-x < δ1
  · have j := p1 hx (by simpa [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hx.2),neg_sub] using hx1)
    rw [Real.dist_eq,h1,sub_zero] at j
    exact j.le.trans (le_add_of_nonneg_right (mul_nonneg hC hprod))
  have H : δ0*δ1 ≤ x*(1-x) :=
    mul_le_mul (le_of_not_gt hx0) (le_of_not_gt hx1) hδ1.le hx.1
  calc
    |f x| ≤ M := by simpa [Real.norm_eq_abs] using hM x hx
    _ ≤ max M 0 := le_max_left _ _
    _ = C*(δ0*δ1) := by unfold C; rw [div_mul_cancel₀ _ (mul_ne_zero hδ0.ne' hδ1.ne')]
    _ ≤ C*(x*(1-x)) := mul_le_mul_of_nonneg_left H hC
    _ ≤ ε+C*(x*(1-x)) := le_add_of_nonneg_left he.le

private lemma trace_abs_bound {a : UnitAddTorus d → ℝ} (ha : Occupation a)
    (S : Finset (d → ℤ)) {f : ℝ → ℝ} {ε C : ℝ}
    (h : ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ ε+C*(x*(1-x))) :
    |SiteTrace.trace ha f S| ≤ S.card*ε+
      C*SiteTrace.trace ha (fun x => x*(1-x)) S := by
  unfold SiteTrace.trace
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have he := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => h _ (SiteTrace.eigenvalue_mem ha S i))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at he
  simp only [Finset.sum_const,
    Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at he
  exact he

theorem projection_trace_limit {E : Set (UnitAddTorus d)} (m : MeasurableSet E)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (h0 : f 0 = 0) (h1 : f 1 = 0) :
    Tendsto (fun n : ℕ =>
      SiteTrace.trace (sea m) f (box d n) / ((box d n).card:ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨C,hC,dom⟩ := continuous_endpoint_bound hf h0 h1 (show 0 < ε/2 by positivity)
  have hlim : Tendsto (fun n : ℕ => C *
      (SiteTrace.trace (sea m) (fun x => x*(1-x)) (box d n) / ((box d n).card:ℝ)))
      atTop (𝓝 0) := by simpa using (variance_limit m).const_mul C
  filter_upwards [Metric.tendsto_nhds.mp hlim (ε/2) (by positivity)] with n hn
  rw [Real.dist_eq,sub_zero] at hn ⊢
  have pos : 0 < ((box d n).card : ℝ) := by exact_mod_cast card_pos (d := d) n
  have b := trace_abs_bound (sea m) (box d n) dom
  have b' := div_le_div_of_nonneg_right b pos.le
  rw [abs_div,abs_of_pos pos]
  calc
    _ ≤ _ := b'
    _ = ε/2 + C *
        (SiteTrace.trace (sea m) (fun x => x*(1-x)) (box d n) / ((box d n).card:ℝ)) := by
      field_simp
    _ < ε := by linarith [le_abs_self (C *
      (SiteTrace.trace (sea m) (fun x => x*(1-x)) (box d n) / ((box d n).card:ℝ)))]

#print axioms variance_limit
#print axioms projection_trace_limit

end Lattice.SiteBoxes
