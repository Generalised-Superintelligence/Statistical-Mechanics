module

public import Lattice.WarmMeanApproxCore
public import Lattice.WarmApprox

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology UnitAddTorus Polynomial
open scoped Classical
open Lattice.Symbol Lattice.Crystal Lattice.ConvexSample Lattice.Rescale
open Continuum.Renyi (entropy)

namespace Lattice.WarmMeanApprox

variable {d κ : Type*} [Fintype d] {a : UnitAddTorus d → ℝ} {D : Set (d → ℝ)}

theorem variance_polynomial : (X - X^2 : Polynomial ℝ).eval = LayerTransfer.variance := by
  funext x
  simp [LayerTransfer.variance]
  ring

theorem variance_limit (ha : Occupation a) (bd : Bornology.IsBounded D)
    {L : κ → ℝ} {l : Filter κ} (B : (ℝ → ℝ) → ℝ)
    (hPoly : ∀ p : Polynomial ℝ,
      Tendsto (fun n ↦ normalizedMean ha bd (L n) p.eval) l (𝓝 (B p.eval))) :
    Tendsto (fun n ↦ normalizedMean ha bd (L n) LayerTransfer.variance) l (𝓝 (B LayerTransfer.variance)) := by
  rw [← variance_polynomial]
  exact hPoly _

/-- A limit for polynomial statistics extends to every integrable test
which can be approximated with arbitrarily small Taylor remainders,
provided the proposed limiting functional obeys the matching estimate. -/
theorem limit_of_approximation (ha : Occupation a) (op : IsOpen D) (bd : Bornology.IsBounded D)
    {L : κ → ℝ} {l : Filter κ} (hL : ∀ᶠ n in l, 0 < L n)
    {u v : ℝ} (hrange : ∀ t, a t ∈ Icc u v) {f : ℝ → ℝ} (hf : Integrable (fun t ↦ f (a t)))
    (B : (ℝ → ℝ) → ℝ)
    (hPoly : ∀ p : Polynomial ℝ, Tendsto (fun n ↦ normalizedMean ha bd (L n) p.eval) l (𝓝 (B p.eval)))
    (happrox : ∀ ε > 0, ∃ (p : Polynomial ℝ) (g : ℝ → ℝ),
      WarmJensen.TaylorBound (fun x ↦ f x-p.eval x) g u v ε ∧
      |B f - B p.eval| ≤ ε * B LayerTransfer.variance) :
    Tendsto (fun n ↦ normalizedMean ha bd (L n) f) l (𝓝 (B f)) := by
  let C := |B LayerTransfer.variance| + 1
  have hC : 0 < C := by unfold C; positivity
  have hbC : B LayerTransfer.variance < C := by unfold C; linarith [le_abs_self (B LayerTransfer.variance)]
  have hvar := variance_limit ha bd B hPoly
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (3*C)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδC : δ*C = ε/3 := by unfold δ; field_simp
  obtain ⟨p,g,ht,hB⟩ := happrox δ hδ
  have hfp := WarmJensen.integrable_comp ha p.continuous
  have hres : Integrable (fun t ↦ f (a t)-p.eval (a t)) := hf.sub hfp
  filter_upwards [hL, hvar.eventually (gt_mem_nhds hbC),
    Metric.tendsto_nhds.mp (hPoly p) (ε/3) (by positivity)] with n hn hv hp
  have hmean : |normalizedMean ha bd (L n) f - normalizedMean ha bd (L n) p.eval| ≤ δ*C := by
    rw [← mean_sub ha op bd hn hf hfp]
    exact (mean_bound ha op bd hn hrange hres ht).trans (mul_le_mul_of_nonneg_left hv.le hδ.le)
  have hb : |B p.eval - B f| ≤ δ*C := by
    rw [abs_sub_comm]
    exact hB.trans (mul_le_mul_of_nonneg_left hbC.le hδ.le)
  rw [Real.dist_eq] at hp ⊢
  calc
    _ ≤ |normalizedMean ha bd (L n) f - normalizedMean ha bd (L n) p.eval| +
        |normalizedMean ha bd (L n) p.eval - B p.eval| + |B p.eval - B f| := by
        have h1 := abs_sub_le (normalizedMean ha bd (L n) f) (normalizedMean ha bd (L n) p.eval) (B f)
        have h2 := abs_sub_le (normalizedMean ha bd (L n) p.eval) (B p.eval) (B f)
        linarith
    _ < ε := by linarith

/-- Polynomial limits and the variance-continuous limiting functional
determine the fixed-temperature shift mean of any positive-index Rényi
entropy. -/
theorem entropy_limit (ha : Occupation a) (op : IsOpen D) (bd : Bornology.IsBounded D)
    {L : κ → ℝ} {l : Filter κ} (hL : ∀ᶠ n in l, 0 < L n)
    {u v : ℝ} (hu : 0 < u) (hv : v < 1) (hrange : ∀ t, a t ∈ Icc u v)
    (α : ℝ) (hα : 0 < α) (B : (ℝ → ℝ) → ℝ)
    (hPoly : ∀ p : Polynomial ℝ, Tendsto (fun n ↦ normalizedMean ha bd (L n) p.eval) l (𝓝 (B p.eval)))
    (hB : ∀ ε > 0, ∀ p : Polynomial ℝ,
      WarmJensen.TaylorBound (fun x ↦ entropy α x-p.eval x)
        (deriv (fun x ↦ entropy α x-p.eval x)) u v ε →
      |B (entropy α) - B p.eval| ≤ ε * B LayerTransfer.variance) :
    Tendsto (fun n ↦ normalizedMean ha bd (L n) (entropy α)) l (𝓝 (B (entropy α))) := by
  have hcont : ContinuousOn (entropy α) (Icc u v) := fun t ht ↦
    (WarmCosine.entropy_smooth α ⟨hu.trans_le ht.1, ht.2.trans_lt hv⟩).continuousAt.continuousWithinAt
  apply limit_of_approximation ha op bd hL hrange (integrable_on_range ha hrange hcont) B hPoly
  intro ε hε
  obtain ⟨p,_,hT,_,_⟩ := WarmApprox.entropy_approximation α hα hu hv hε
  exact ⟨p, deriv (fun x ↦ entropy α x-p.eval x), hT, hB ε hε p hT⟩

end Lattice.WarmMeanApprox
