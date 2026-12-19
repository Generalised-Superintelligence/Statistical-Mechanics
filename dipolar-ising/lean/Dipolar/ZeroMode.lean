module

public import Dipolar.StaggerBound

/-!
# Separating the zero transverse frequency

For the ordinary interaction the j = 0 part has moments 2/(n+1)^2.
All other frequencies give ratios at most exp(-2π). Both statements
hold for the positive measure constructed from the pulse overlap.
-/

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open Dipolar.PhysicalMix Dipolar.Periodization Dipolar.Wave

namespace Dipolar.ZeroMode

def central : Set Space := {p | p.2 = 0}

theorem measurable : MeasurableSet central :=
  measurable_snd (measurableSet_singleton 0)

theorem off_center : ∀ᵐ p ∂law false, p ∉ central → ratio false p ≤ 1/400 := by
  filter_upwards [ae_restrict_mem (μ := base) (region_measurable false)] with p hp
  rcases p with ⟨x,j⟩
  obtain ⟨a,b⟩ := hp
  intro hj
  change j ≠ 0 at hj
  have h : 1 ≤ other false (x,j) + x := by
    simp [other,shift] at a b ⊢
    rcases le_or_gt 0 j with k|k
    · linarith [show (1:ℝ) ≤ j by exact_mod_cast (show 1 ≤ j by omega)]
    · linarith [show (j:ℝ) ≤ -1 by exact_mod_cast (show j ≤ -1 by omega)]
  refine le_trans (b := exp (-π)^2) ?_ (by nlinarith [StaggerBound.exp_bound,exp_pos (-π)])
  rw [ratio,← exp_nat_mul,exp_le_exp]
  push_cast
  change -(2*π) * (other false (x,j) + x) ≤ _
  nlinarith only [h,pi_pos]

theorem fiber (n : ℝ) (x : ℝ) :
    (∫ j, central.indicator (density false n) (x,j) ∂Measure.count) =
      (Ioi (0:ℝ)).indicator (fun y => y * exp (-(4*π*n*y))) x := by
  have a (j : ℤ) : central.indicator (density false n) (x,j) =
      ({0} : Set ℤ).indicator (fun _ => pulse n x * pulse n x) j := by
    by_cases b : j = 0 <;> simp [central,b,density,other,shift]
  simp_rw [a]
  rw [integral_indicator (measurableSet_singleton _)]
  simp only [integral_const,measureReal_def,Measure.restrict_apply MeasurableSet.univ,
    univ_inter,Measure.count_singleton,ENNReal.toReal_one,one_smul]
  by_cases hx : 0 < x
  · rw [indicator_of_mem hx,pulse,mul_mul_mul_comm,Real.mul_self_sqrt hx.le,← exp_add]
    congr 2
    ring
  · rw [indicator_of_notMem hx,pulse_zero n (le_of_not_gt hx),zero_mul]

theorem value {n : ℝ} (hn : 0 < n) :
    (∫ p, central.indicator (density false n) p ∂law false) = scale * (2/n^2) := by
  unfold law
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,base,
    integral_prod _ ((density_integrable false hn).indicator measurable)]
  · simp_rw [fiber n]
    rw [integral_indicator measurableSet_Ioi]
    have e : (∫ x : ℝ in Ioi 0, x * exp (-(4*π*n*x))) = (1 / (4*π*n))^2 := by
      have gamma : Real.Gamma 2 = 1 := by
        rw [show (2:ℝ)=1+1 by norm_num,Real.Gamma_add_one one_ne_zero,Real.Gamma_one,mul_one]
      simpa only [show (2:ℝ)-1=1 by norm_num,Real.rpow_one,gamma,mul_one,Real.rpow_two] using
        Real.integral_rpow_mul_exp_neg_mul_Ioi (show (0:ℝ) < 2 by norm_num)
          (by positivity : 0 < 4*π*n)
    rw [e,scale]
    field_simp
    ring
  · intro p h
    by_cases c : p ∈ central
    · rw [indicator_of_mem c]
      by_cases x : 0 < p.1
      · have y : other false p ≤ 0 := le_of_not_gt fun hy => h ⟨x,hy⟩
        rw [density,pulse_zero n y,zero_mul]
      · rw [density,pulse_zero n (le_of_not_gt x),mul_zero]
    · exact indicator_of_notMem c _

def HasMoment (f : ℝ → ℝ) (a : ℝ) :=
  IntegrableOn (fun p => amplitude false p * f (ratio false p)) central (law false) ∧
    (∫ p in central, amplitude false p * f (ratio false p) ∂law false) = a

theorem power (n : ℕ) : HasMoment (fun r => r^n) (2/((n:ℝ)+1)^2) := by
  refine ⟨(PhysicalMix.term_integrable false n).integrableOn,?_⟩
  simp_rw [density_factor]
  rw [integral_div,← integral_indicator measurable,value (by positivity),
    mul_div_cancel_left₀ _ scale_pos.ne']

theorem constant (b : ℝ) : HasMoment (fun _ => b) (2*b) := by
  have i : Integrable (amplitude false) (law false) := by
    simpa using PhysicalMix.term_integrable false 0
  have h : (∫ p in central, amplitude false p ∂law false) = 2 := by simpa using (power 0).2
  exact ⟨(i.mul_const b).integrableOn,by rw [integral_mul_const,h]⟩

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem HasMoment.add (u : HasMoment f a) (v : HasMoment g b) :
    HasMoment (fun r => f r + g r) (a + b) := by
  unfold HasMoment
  simp_rw [mul_add]
  exact ⟨u.1.add v.1,by rw [integral_add u.1 v.1,u.2,v.2]⟩

theorem HasMoment.smul (u : HasMoment f a) (z : ℝ) :
    HasMoment (fun r => z * f r) (z * a) := by
  unfold HasMoment
  simp_rw [mul_left_comm (amplitude false _) z]
  exact ⟨u.1.const_mul _,by rw [integral_const_mul,u.2]⟩

end Dipolar.ZeroMode
