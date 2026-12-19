module

public import Lattice.FlowLogisticCore

/-!
# Uniform control of the removed thermal phase near the diagonal

When the energy difference is at most one, the interaction is bounded
by three times the logistic density at the midpoint of the two energies.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open Continuum.LogisticLaw (density)
namespace Lattice.FlowLogistic

theorem interaction_formula (s r : ℝ) :
    interaction s r = (exp s+exp r)/((1+exp s)*(1+exp r)) := by
  have hs : 0 < 1+exp s := by positivity
  have hr : 0 < 1+exp r := by positivity
  unfold interaction p
  field_simp [hs.ne',hr.ne']
  ring

theorem density_formula (s : ℝ) : density s = exp s/(1+exp s)^2 := by
  have hs : 0 < 1+exp s := by positivity
  unfold density
  rw [sigmoid_def,exp_neg]
  field_simp [exp_ne_zero s,hs.ne']
  ring

theorem exp_half_le_two : exp (1/2:ℝ) ≤ 2 := by
  have he : exp (1/2:ℝ)^2 = exp 1 := by rw [pow_two,← exp_add]; norm_num
  by_contra! h
  nlinarith [sq_nonneg (exp (1/2:ℝ)-2),exp_one_lt_three]

theorem half_exp_sum_bound {d : ℝ} (h : |d| ≤ 1) : exp (d/2)+exp (-(d/2)) ≤ 3 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  rcases le_total 0 d with hpos|hneg
  · have a : exp (d/2) ≤ 2 := (exp_le_exp.mpr (by linarith : d/2 ≤ 1/2)).trans exp_half_le_two
    have b : exp (-(d/2)) ≤ 1 := by rw [← exp_zero,exp_le_exp]; linarith
    linarith
  · have a : exp (-(d/2)) ≤ 2 := (exp_le_exp.mpr (by linarith : -(d/2) ≤ 1/2)).trans exp_half_le_two
    have b : exp (d/2) ≤ 1 := by rw [← exp_zero,exp_le_exp]; linarith
    linarith

theorem interaction_midpoint {d : ℝ} (h : |d| ≤ 1) (s : ℝ) :
    interaction (s+d) s ≤ 3*density (s+d/2) := by
  let X := exp (s+d/2)
  have Xpos : 0 < X := exp_pos _
  have hsum : exp (s+d)+exp s = X*(exp (d/2)+exp (-(d/2))) := by
    unfold X
    rw [mul_add,← exp_add,← exp_add]
    congr 1 <;> congr 1 <;> ring
  have hprod : exp (s+d)*exp s = X^2 := by
    unfold X
    rw [← exp_add,pow_two,← exp_add]
    congr 1
    ring
  have hlow : 2 ≤ exp (d/2)+exp (-(d/2)) := by linarith [add_one_le_exp (d/2),add_one_le_exp (-(d/2))]
  have hslo : 2*X ≤ exp (s+d)+exp s := by
    rw [hsum,mul_comm 2 X]
    exact mul_le_mul_of_nonneg_left hlow Xpos.le
  have hshi : exp (s+d)+exp s ≤ 3*X := by
    rw [hsum,mul_comm 3 X]
    exact mul_le_mul_of_nonneg_left (half_exp_sum_bound h) Xpos.le
  have hden : (1+X)^2 ≤ (1+exp (s+d))*(1+exp s) := by
    nlinarith [hprod,hslo]
  rw [interaction_formula,density_formula]
  change (exp (s+d)+exp s)/((1+exp (s+d))*(1+exp s)) ≤ 3*(X/(1+X)^2)
  calc
    _ ≤ (3*X)/((1+exp (s+d))*(1+exp s)) := div_le_div_of_nonneg_right hshi (by positivity)
    _ ≤ (3*X)/(1+X)^2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = _ := by ring

theorem density_mass : (∫ s, density s) = 1 := by
  have h : (∫ s : ℝ, (1:ℝ) ∂Continuum.LogisticLaw.law) = 1 := by simp
  rw [Continuum.LogisticDensity.representation,integral_withDensity_eq_integral_toReal_smul
    Continuum.LogisticDensity.measurable_phi (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  simpa [Continuum.LogisticDensity.phi,ENNReal.toReal_ofReal (Continuum.LogisticLaw.positive _),smul_eq_mul] using h

theorem residue_pointwise {δ d : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (s : ℝ) :
    |residue δ d s| ≤ 3*density (s+d/2) := by
  by_cases h : |d| < δ
  · rw [residue_eq_interaction h,abs_of_nonneg (interaction_nonneg ..)]
    exact interaction_midpoint (h.le.trans hδ1) s
  · rw [residue_eq_zero hδ (le_of_not_gt h),abs_zero]
    exact mul_nonneg (by norm_num) (Continuum.LogisticLaw.positive _)

theorem residue_integrable {δ d : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Integrable (fun s => |residue δ d s|) := by
  have hdom : Integrable (fun s => 3*density (s+d/2)) :=
    (Continuum.ChordDensity.shifted_finite (d/2)).const_mul 3
  refine hdom.mono' ?_ ?_
  · have h : Continuous (residue δ d) := by
      have hp : Continuous (fun s => p (s+d)) := p_continuous.comp (continuous_id.add continuous_const)
      unfold residue interaction
      exact ((hp.add p_continuous).sub ((continuous_const.mul hp).mul p_continuous)).sub
        ((p_continuous.sub hp).mul continuous_const)
    exact h.abs.aestronglyMeasurable
  · exact ae_of_all _ fun s => by
      rw [Real.norm_eq_abs,abs_abs]
      exact residue_pointwise hδ hδ1 s

theorem residue_integral_bound {δ d : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (∫ s, |residue δ d s|) ≤ 3 := by
  have hdom : Integrable (fun s => 3*density (s+d/2)) :=
    (Continuum.ChordDensity.shifted_finite (d/2)).const_mul 3
  refine (integral_mono (residue_integrable hδ hδ1) hdom (residue_pointwise hδ hδ1)).trans_eq ?_
  rw [integral_const_mul,integral_add_right_eq_self,density_mass,mul_one]

#print axioms residue_integral_bound
#print axioms phase_identity
#print axioms c_bound

end Lattice.FlowLogistic
