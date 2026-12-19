module
public import Mathlib.Analysis.ODE.Gronwall
@[expose] public section
noncomputable section
open Set Filter Real
namespace Lattice.FlowEstimate

theorem exp_sub_one_bound (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
  rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero x)] at h'
  linarith

theorem gronwall_zero_bound {C δ t : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ) :
    gronwallBound 0 C δ t ≤ t * Real.exp (C*t) * δ := by
  by_cases hz : C = 0
  · subst C
    simp [gronwallBound_K0, mul_comm]
  · have hp : 0 < C := lt_of_le_of_ne hC (Ne.symm hz)
    simp only [gronwallBound_of_K_ne_0 hz, zero_mul, zero_add]
    calc
      δ / C * (Real.exp (C*t) - 1) ≤ δ / C * ((C*t) * Real.exp (C*t)) :=
        mul_le_mul_of_nonneg_left (exp_sub_one_bound (C*t)) (div_nonneg hδ hC)
      _ = t * Real.exp (C*t) * δ := by field_simp

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem norm_bound_on {R R' : ℝ → V} {C δ T : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hzero : R 0 = 0) (hc : ContinuousOn R (Icc 0 T))
    (hder : ∀ u ∈ Ico 0 T, HasDerivWithinAt R (R' u) (Ici u) u)
    (hbound : ∀ u ∈ Ico 0 T, ‖R' u‖ ≤ C*‖R u‖+δ) :
    ∀ t ∈ Icc 0 T, ‖R t‖ ≤ t * Real.exp (C*t) * δ := by
  intro t ht
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hc hder
    (show ‖R 0‖ ≤ 0 by simp [hzero]) hbound t ht
  rw [sub_zero] at h
  exact h.trans (gronwall_zero_bound hC hδ)

theorem norm_bound {R R' : ℝ → V} {C δ t : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hzero : R 0 = 0) (hder : ∀ u, HasDerivAt R (R' u) u)
    (hbound : ∀ u, |u| ≤ |t| → ‖R' u‖ ≤ C*‖R u‖+δ) :
    ‖R t‖ ≤ |t| * Real.exp (C*|t|) * δ := by
  have hc : Continuous R := continuous_iff_continuousAt.mpr fun u => (hder u).continuousAt
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    apply norm_bound_on hC hδ hzero hc.continuousOn
      (fun u _ => (hder u).hasDerivWithinAt) _ t ⟨ht,le_rfl⟩
    intro u hu
    exact hbound u (by rw [abs_of_nonneg hu.1, abs_of_nonneg ht]; exact hu.2.le)
  · have ht' : 0 ≤ -t := by linarith
    have hder' : ∀ u, HasDerivAt (fun s => R (-s)) (-R' (-u)) u := by
      intro u
      simpa only [Function.comp_def, neg_one_smul] using
        (hder (-u)).scomp u (hasDerivAt_neg u)
    have hzero' : R (-0) = 0 := by simpa using hzero
    have h' := norm_bound_on (R := fun u => R (-u)) (R' := fun u => -R' (-u))
      hC hδ hzero' (hc.comp continuous_neg).continuousOn
      (fun u _ => (hder' u).hasDerivWithinAt) (T := -t)
    have hb : ∀ u ∈ Ico 0 (-t), ‖-R' (-u)‖ ≤ C*‖R (-u)‖+δ := by
      intro u hu
      rw [norm_neg]
      exact hbound (-u) (by rw [abs_neg, abs_of_nonneg hu.1, abs_of_neg (lt_of_not_ge ht)]; exact hu.2.le)
    simpa [abs_of_neg (lt_of_not_ge ht)] using h' hb (-t) ⟨ht', le_rfl⟩

end Lattice.FlowEstimate
