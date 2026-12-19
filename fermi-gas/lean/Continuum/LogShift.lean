module

public import Continuum.RenyiMean

/-!
# The logarithmic reference shift at both ends of the spectrum
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open Real (exp log)
open Continuum.EndpointShift (Tails)
open Continuum.ShiftIntegral (coefficient)
open Continuum.SpectrumCount (domain)
open Continuum.LogisticLaw (logit)
namespace Continuum.LogShift

def reference (t : ℝ) := -logit t
def density (t : ℝ) : ℂ := reference t

theorem measurable : Measurable density :=
  Complex.continuous_ofReal.measurable.comp LogisticLaw.measurable.neg

theorem basic :
    Integrable log domain ∧ Integrable (fun t => log (1-t)) domain := by
  have e : (∫ x, log x ∂domain) = -1 := by
    rw [domain,setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le zero_le_one,
      integral_log]
    simp
  have d : (∫ x, log (1-x) ∂domain) = -1 := by
    rw [domain,setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_left,integral_log]
    simp
  constructor
  · by_contra h
    rw [integral_undef h] at e
    norm_num at e
  by_contra h
  rw [integral_undef h] at d
  norm_num at d

theorem finite : Integrable reference domain := (basic.1.sub basic.2).neg

theorem zero : (∫ t, reference t ∂domain) = 0 := by
  simp only [reference,logit,integral_neg,integral_sub basic.1 basic.2]
  rw [domain,setIntegral_congr_set Ioo_ae_eq_Ioc,setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left]
  simp

theorem reflect (t : ℝ) : reference (1-t) = -reference t := by
  simp [reference,logit,neg_sub]

theorem cut (f : ℝ → ℝ) {a b : ℝ} (p : 0 ≤ a) (l : a ≤ b) (h : b ≤ 1) :
    (∫ x in Icc a b, f x ∂domain) = ∫ x in a..b, f x := by
  rw [setIntegral_congr_set Ioo_ae_eq_Icc.symm,domain,Measure.restrict_restrict_of_subset
    (Ioo_subset_Ioo p h),intervalIntegral.integral_of_le l,integral_Ioc_eq_integral_Ioo]

theorem left {r : ℝ} (p : r ∈ Ioc (0:ℝ) 1) :
    (∫ t in Icc 0 r, |reference t| ∂domain) ≤ 2*r - r*log r := by
  have a := basic.1.integrableOn (s := Icc 0 r)
  have b := basic.2.integrableOn (s := Icc 0 r)
  refine (integral_mono_ae finite.abs.integrableOn (a.neg.sub' b) ?_).trans ?_
  · filter_upwards [ae_restrict_of_ae
      (show ∀ᵐ t ∂domain, t ∈ Ioo (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioo)] with t k
    have j := Real.log_nonpos k.1.le k.2.le
    have d := Real.log_nonpos (sub_nonneg.mpr k.2.le) (sub_le_self 1 k.1.le)
    change |reference t| ≤ -log t - log (1-t)
    rw [reference,logit,abs_neg,abs_le]
    constructor <;> linarith
  rw [integral_sub a.neg b]
  simp only [Pi.neg_apply]
  rw [integral_neg,cut log le_rfl p.1.le p.2,
    cut (fun t => log (1-t)) le_rfl p.1.le p.2,intervalIntegral.integral_comp_sub_left,
    integral_log,integral_log]
  simp only [Real.log_zero,Real.log_one,sub_zero,mul_zero]
  have y := sub_nonneg.mpr p.2
  nlinarith [mul_nonpos_of_nonneg_of_nonpos y (Real.log_nonpos y (sub_le_self _ p.1.le))]

theorem right {r : ℝ} (p : r ∈ Ioc (0:ℝ) 1) :
    (∫ t in Icc (1-r) 1, |reference t| ∂domain) ≤ 2*r - r*log r := by
  refine le_trans (le_of_eq ?_) (left p)
  rw [cut _ (sub_nonneg.mpr p.2) (sub_le_self _ p.1.le) le_rfl,cut _ le_rfl p.1.le p.2]
  have w := intervalIntegral.integral_comp_sub_left (a:=0) (b:=r)
    (fun t => |reference t|) 1
  simp_rw [reflect,abs_neg,sub_zero] at w
  exact w.symm

theorem cost {q r : ℝ} (a : 0 < q) (p : r ∈ Ioc (0:ℝ) 1) :
    2*r - r*log r ≤ (2+q⁻¹)*r^(1-q) := by
  have u := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos p.1 (-q))
  rw [Real.log_rpow p.1] at u
  have s : -log r ≤ q⁻¹ * r^(-q) := (le_inv_mul_iff₀ a).mpr (by linarith)
  have z : r ≤ r^(1-q) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge p.1 p.2 (sub_le_self 1 a.le)
  have j : r^(1-q) = r*r^(-q) := by rw [sub_eq_add_neg,Real.rpow_add p.1,Real.rpow_one]
  rw [add_mul,sub_eq_add_neg,← mul_neg]
  refine add_le_add (by linarith) ?_
  rw [j,mul_left_comm]
  exact mul_le_mul_of_nonneg_left s p.1.le

theorem tails {q : ℝ} (p : 0 < q) : Tails domain density q (2+q⁻¹) := by
  refine ⟨ae_restrict_mem measurableSet_Ioo,measurable,finite.ofReal,?_,?_⟩
  · intro r h
    simp only [density,Complex.norm_real,Real.norm_eq_abs]
    exact (left h).trans (cost p h)
  intro r h
  simp only [density,Complex.norm_real,Real.norm_eq_abs]
  exact (right h).trans (cost p h)

theorem entropy {α : ℝ} (a : 0 < α) :
    Integrable (fun t => Complex.ofReal (deriv (Renyi.entropy α) t) * density t) domain := by
  obtain ⟨δ,b,C,k⟩ := RenyiStrip.test a
  obtain ⟨q,l,r⟩ := exists_between (lt_min k.rate (zero_lt_one' ℝ))
  exact (ShiftIntegral.formula
    (EndpointShift.weighted (tails (half_pos l)) ⟨l,r.trans_le (min_le_right ..)⟩)
    k (r.trans_le (min_le_left ..))).1

end Continuum.LogShift
