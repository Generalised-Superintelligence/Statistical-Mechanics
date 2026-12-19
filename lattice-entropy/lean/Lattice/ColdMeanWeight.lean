module

public import Lattice.ColdWalkKernel
public import Lattice.ColdCumulant

/-! Summable majorants for labelled walks with a first moment. -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open MeasureTheory Filter Topology Finset
namespace Lattice.ColdMean

variable {G ι : Type*} [AddCommGroup G] [Fintype ι]

theorem one_add_sum_le_prod {β : Type*} (s : Finset β) (w : β → ℝ)
    (h : ∀ i ∈ s, 0 ≤ w i) :
    1 + ∑ i ∈ s, w i ≤ ∏ i ∈ s, (1+w i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : 0 ≤ ∑ j ∈ s, w j := sum_nonneg (fun j hj => h j (mem_insert_of_mem hj))
    have hw : 0 ≤ w i := h i (mem_insert_self _ _)
    have b := ih (fun j hj => h j (mem_insert_of_mem hj))
    rw [sum_insert hi,prod_insert hi]
    calc
      _ ≤ (1+w i)*(1+∑ j ∈ s, w j) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left b (by positivity)

omit [AddCommGroup G] in
theorem summable_coeff_norm {c : G → ℂ} {w : G → ℝ} (hw : ∀ h, 0 ≤ w h)
    (h : Summable (fun v => (1+w v)*‖c v‖)) : Summable (fun v => ‖c v‖) := by
  refine h.of_nonneg_of_le (fun v => norm_nonneg _) (fun v => ?_)
  exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [hw v])

omit [AddCommGroup G] in
theorem mass_moment {c : G → ℂ} {w : G → ℝ} (hw : ∀ h, 0 ≤ w h)
    (h : Summable (fun v => (1+w v)*‖c v‖)) :
    Summable (fun z : ι → G => ‖ColdWalk.mass c z‖ * ∑ i, w (z i)) := by
  let q : G → ℂ := fun h => ↑((1+w h)*‖c h‖)
  have hq : Summable (fun h => ‖q h‖) := by
    have hn (v : G) : 0 ≤ (1+w v)*‖c v‖ := mul_nonneg (by linarith [hw v]) (norm_nonneg _)
    simpa only [q,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn _)] using h
  have H := ColdWalk.summable_mass_norm (ι := ι) hq
  apply H.of_nonneg_of_le
  · intro z
    exact mul_nonneg (norm_nonneg _) (sum_nonneg (fun i _ => hw (z i)))
  · intro z
    have hsum : (∑ i, w (z i)) ≤ ∏ i, (1+w (z i)) :=
      (le_add_of_nonneg_left zero_le_one).trans (one_add_sum_le_prod univ _ (fun i _ => hw (z i)))
    have eq : ‖ColdWalk.mass q z‖ = ‖ColdWalk.mass c z‖ * ∏ i, (1+w (z i)) := by
      simp only [ColdWalk.mass,norm_prod,q,Complex.norm_real,Real.norm_eq_abs]
      have hpos (i : ι) : 0 ≤ (1+w (z i))*‖c (z i)‖ :=
        mul_nonneg (by linarith [hw (z i)]) (norm_nonneg _)
      simp only [abs_of_nonneg (hpos _),Finset.prod_mul_distrib]
      ring
    rw [eq]
    exact mul_le_mul_of_nonneg_left hsum (norm_nonneg _)

/-- Dominated convergence for a closed-walk response that is bounded by
the sum of displacement lengths. -/
theorem weighted_tendsto {c : G → ℂ} {w : G → ℝ} (hw : ∀ h, 0 ≤ w h)
    (h : Summable (fun v => (1+w v)*‖c v‖))
    {F : ℝ → (ι → G) → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (lim : ∀ z : ι → G, (∑ i, z i) = 0 → Tendsto (fun L => F L z) atTop (𝓝 0))
    (bound : ∀ᶠ L in atTop, ∀ z : ι → G, (∑ i, z i) = 0 →
      |F L z| ≤ C*(∑ i, w (z i))) :
    Tendsto (fun L : ℝ => ∑' z : ι → G, if (∑ i, z i) = 0
      then ColdWalk.mass c z * (F L z : ℂ) else 0) atTop (𝓝 0) := by
  have s := (mass_moment (ι := ι) hw h).mul_left C
  have v : ∀ z : ι → G, Tendsto (fun L : ℝ => if (∑ i, z i) = 0
      then ColdWalk.mass c z * (F L z : ℂ) else 0) atTop (𝓝 (0:ℂ)) := by
    intro z
    by_cases hz : (∑ i, z i) = 0
    · simpa only [ite_eq_left hz,Complex.ofReal_zero,mul_zero,Function.comp_def] using
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp (lim z hz)).const_mul (ColdWalk.mass c z))
    · simp only [ite_eq_right hz]
      exact tendsto_const_nhds
  have b : ∀ᶠ L in atTop, ∀ z : ι → G,
      ‖if (∑ i, z i) = 0 then ColdWalk.mass c z * (F L z : ℂ) else 0‖ ≤
        C * (‖ColdWalk.mass c z‖ * ∑ i, w (z i)) := by
    filter_upwards [bound] with L hb
    intro z
    by_cases hz : (∑ i, z i) = 0
    · rw [ite_eq_left hz,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hb z hz) (norm_nonneg _)).trans_eq (by ring)
    · rw [ite_eq_right hz,norm_zero]
      exact mul_nonneg hc (mul_nonneg (norm_nonneg _) (sum_nonneg (fun i _ => hw _)))
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence s v b

#print axioms weighted_tendsto

end Lattice.ColdMean
