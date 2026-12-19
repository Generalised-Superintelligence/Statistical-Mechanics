module

public import Continuum.ChordDensity

/-!
# Endpoint bounds for the continuous correction

The cubic bound in the log-odds coordinate costs an arbitrarily small
power at the endpoints. The same cost controls the total mass and
both interval tails.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Real
open Continuum.SpectrumCount (domain)
open Continuum.EndpointShift (Tails)
namespace Continuum.ChordDensity

def endpointConstant (q : ℝ) := cubicConstant * (3/q)^3

def budget (q : ℝ) := endpointConstant q/(1-q) + 2*(∫ t, ‖density t‖ ∂domain)

theorem endpointConstant_nonneg {q : ℝ} (p : 0 < q) : 0 ≤ endpointConstant q := by
  unfold endpointConstant
  exact mul_nonneg cubicConstant_nonneg (by positivity)

private theorem log_power {q t : ℝ} (p : 0 < q) (h : t ∈ Ioc (0:ℝ) 1) :
    -log t ≤ (3/q) * t ^ (-q/3) := by
  have b := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h.1 (-q/3))
  rw [Real.log_rpow h.1] at b
  have a : 0 < q/3 := by positivity
  have v : -log t ≤ (q/3)⁻¹ * t^(-q/3) :=
    (le_inv_mul_iff₀ a).mpr (by nlinarith only [b])
  simpa only [inv_div] using v

theorem pointwise_left {q t : ℝ} (p : 0 < q) (h : t ∈ Ioo (0:ℝ) 1)
    (small : t ≤ 1/2) :
    ‖density t‖ ≤ endpointConstant q * t^(-q) := by
  have a := Real.log_nonpos (sub_nonneg.mpr h.2.le) (sub_le_self _ h.1.le)
  have b := Real.log_le_log h.1 (show t ≤ 1-t by linarith)
  have c : |LogisticLaw.logit t| ≤ -log t := by
    rw [LogisticLaw.logit,abs_of_nonpos (sub_nonpos.mpr b)]
    linarith
  have d := pow_le_pow_left₀ (abs_nonneg _) (c.trans (log_power p ⟨h.1,h.2.le⟩)) 3
  rw [mul_pow, ← Real.rpow_mul_natCast h.1.le, show (-q/3)*↑(3:ℕ) = -q by push_cast;ring] at d
  rw [density,Complex.norm_real,Real.norm_eq_abs,endpointConstant,mul_assoc]
  exact (eta_bound _).trans (mul_le_mul_of_nonneg_left d cubicConstant_nonneg)

theorem pointwise_right {q t : ℝ} (p : 0 < q) (h : t ∈ Ioo (0:ℝ) 1)
    (large : 1/2 ≤ t) :
    ‖density t‖ ≤ endpointConstant q * (1-t)^(-q) := by
  have inside : 1-t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [h.2],by linarith [h.1]⟩
  have a := pointwise_left p inside (by linarith : 1-t ≤ 1/2)
  rwa [reflect,norm_neg] at a

private theorem majorant_finite {q : ℝ} (p : q < 1) :
    Integrable (fun t : ℝ => t^(-q)) domain ∧
      Integrable (fun t : ℝ => (1-t)^(-q)) domain := by
  have a : IntervalIntegrable (fun t : ℝ => t^(-q)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have b : IntervalIntegrable (fun t : ℝ => (1-t)^(-q)) volume 0 1 := by
    simpa only [sub_zero,sub_self] using (a.comp_sub_left 1).symm
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp a,
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp b⟩

theorem finite_density {q : ℝ} (p : q ∈ Ioo (0:ℝ) 1) : Integrable density domain := by
  have m := majorant_finite p.2
  refine ((m.1.add m.2).const_mul (endpointConstant q)).mono'
    density_measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t h
  simp only [Pi.add_apply,mul_add]
  have a := mul_nonneg (endpointConstant_nonneg p.1) (rpow_nonneg h.1.le (-q))
  have b := mul_nonneg (endpointConstant_nonneg p.1) (rpow_nonneg (sub_nonneg.mpr h.2.le) (-q))
  rcases le_total t (1/2) with k|k
  · exact (pointwise_left p.1 h k).trans (le_add_of_nonneg_right b)
  · exact (pointwise_right p.1 h k).trans (le_add_of_nonneg_left a)

theorem budget_nonneg {q : ℝ} (p : q ∈ Ioo (0:ℝ) 1) : 0 ≤ budget q := by
  unfold budget
  exact add_nonneg (div_nonneg (endpointConstant_nonneg p.1) (sub_nonneg.mpr p.2.le))
    (mul_nonneg (by norm_num) (integral_nonneg (fun _ => norm_nonneg _)))

private theorem left_tail {q v : ℝ} (p : q ∈ Ioo (0:ℝ) 1) (h : v ∈ Ioc (0:ℝ) 1) :
    (∫ t in Icc (0:ℝ) v, ‖density t‖ ∂domain) ≤ budget q * v^(1-q) := by
  have i := (finite_density p).norm
  have u : 0 ≤ endpointConstant q := endpointConstant_nonneg p.1
  have c : 0 ≤ endpointConstant q / (1-q) := div_nonneg u (sub_nonneg.mpr p.2.le)
  have total : 0 ≤ ∫ t, ‖density t‖ ∂domain := integral_nonneg (fun _ => norm_nonneg _)
  have pos : 0 ≤ v^(1-q) := Real.rpow_nonneg h.1.le _
  by_cases thin : v ≤ 1/2
  · have major := ((majorant_finite p.2).1.const_mul (endpointConstant q)).integrableOn
      (s := Icc (0:ℝ) v)
    refine (integral_mono_ae i.integrableOn major ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (show ∀ᵐ t ∂domain, t ∈ Ioo (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioo)]
        with t ht k
      exact pointwise_left p.1 k (ht.2.trans thin)
    · rw [LogShift.cut _ le_rfl h.1.le h.2,intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (show -1 < -q by linarith [p.2])),
        Real.zero_rpow (show -q+1 ≠ 0 by linarith [p.2]),sub_zero,
        show -q+1=1-q by ring]
      unfold budget
      nlinarith only [mul_nonneg total pos,
        show endpointConstant q * (v ^ (1-q) / (1-q)) =
          endpointConstant q / (1-q) * v ^ (1-q) by ring]
  · have base : v ≤ v^(1-q) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge h.1 h.2 (sub_le_self 1 p.1.le)
    refine (setIntegral_le_integral i (ae_of_all _ fun _ => norm_nonneg _)).trans ?_
    have reach : 1 ≤ 2*v^(1-q) := by linarith
    unfold budget
    nlinarith only [mul_nonneg c pos,mul_le_mul_of_nonneg_right reach total]

private theorem right_tail {q v : ℝ} (p : q ∈ Ioo (0:ℝ) 1) (h : v ∈ Ioc (0:ℝ) 1) :
    (∫ t in Icc (1-v) 1, ‖density t‖ ∂domain) ≤ budget q * v^(1-q) := by
  refine le_trans (le_of_eq ?_) (left_tail p h)
  rw [LogShift.cut _ (sub_nonneg.mpr h.2) (sub_le_self _ h.1.le) le_rfl,
    LogShift.cut _ le_rfl h.1.le h.2]
  have w := intervalIntegral.integral_comp_sub_left (a:=0) (b:=v)
    (fun t => ‖density t‖) 1
  simp_rw [reflect,norm_neg,sub_zero] at w
  exact w.symm

theorem tails {q : ℝ} (p : q ∈ Ioo (0:ℝ) 1) :
    Tails domain density q (budget q) :=
  ⟨ae_restrict_mem measurableSet_Ioo,density_measurable,finite_density p,
    fun _ h => left_tail p h,fun _ h => right_tail p h⟩

theorem some_tails {q : ℝ} (p : q ∈ Ioo (0:ℝ) 1) :
    ∃ M : ℝ, 0 ≤ M ∧ Tails domain density q M :=
  ⟨budget q,budget_nonneg p,tails p⟩

end Continuum.ChordDensity
