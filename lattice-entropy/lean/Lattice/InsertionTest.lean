module

public import Continuum.ChordEntropy
public import Continuum.ExcessApproximation
public import Continuum.EntropyGap

/-!
# The scalar Rényi tests for insertion bounds

The derivative on the open occupation interval is integrable, because
the logistic change of variables identifies its weighted derivative
with the derivative of an exponentially decaying profile. Continuity
at the endpoints then supplies the exact antiderivative formula.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open Continuum.Renyi (entropy)
open Continuum.LogisticLaw (density)
open Continuum.ChordEntropy (slope)
namespace Lattice.InsertionTest

variable {α : ℝ}

theorem zero (p : 0 < α) : entropy α 0 = 0 := by
  simp [entropy, Real.zero_rpow p.ne']

theorem one (p : 0 < α) : entropy α 1 = 0 := by
  simpa using (Continuum.Renyi.reflect α 0).trans (zero p)

theorem variance (p : 0 < α) {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    x*(1-x) ≤ entropy α x := Continuum.EntropyGap.variance p h

theorem derivative_coordinate (α u : ℝ) :
    deriv (entropy α) (sigmoid u)*density u = slope α u :=
  Continuum.ChordEntropy.coordinate_derivative (h := Continuum.RenyiMean.profile α)
    (fun _ => rfl) (fun _ k => Continuum.TestDerivative.entropy k α)
    Continuum.ChordEntropy.profile_derivative u

theorem derivative_open (p : 0 < α) : IntegrableOn (deriv (entropy α)) (Ioo 0 1) := by
  change Integrable (deriv (entropy α)) Continuum.SpectrumCount.domain
  apply (Continuum.LogisticCoordinate.finite _).mpr
  have g : Integrable (slope α) := by
    simpa using Continuum.ChordEntropy.slope_finite p 0
  refine g.congr (ae_of_all _ fun u => ?_)
  change slope α u = density u*deriv (entropy α) (sigmoid u)
  rw [mul_comm,derivative_coordinate]

theorem derivative_integrable (p : 0 < α) : IntegrableOn (deriv (entropy α)) (Icc 0 1) :=
  (derivative_open p).congr_set_ae Ioo_ae_eq_Icc.symm

theorem derivative_interval (p : 0 < α) {a c : ℝ} (ha : 0 ≤ a) (h : a ≤ c) (hc : c ≤ 1) :
    IntervalIntegrable (deriv (entropy α)) volume a c :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr
    ((derivative_integrable p).mono_set (Icc_subset_Icc ha hc))

theorem integral_between (p : 0 < α) {a c : ℝ} (ha : 0 ≤ a) (h : a ≤ c) (hc : c ≤ 1) :
    (∫ t in Ioc a c, deriv (entropy α) t) = entropy α c - entropy α a := by
  rw [← intervalIntegral.integral_of_le h]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h
    ((Continuum.ExcessApproximation.regular p).mono (Icc_subset_Icc ha hc))
    (fun t ht => ?_) (derivative_interval p ha h hc)
  exact (Continuum.TestDerivative.entropy ⟨ha.trans_lt ht.1, ht.2.trans_le hc⟩ α).hasDerivAt

theorem integral_formula (p : 0 < α) {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    entropy α x = ∫ t in Ioc 0 x, deriv (entropy α) t := by
  rw [integral_between p le_rfl h.1 h.2,zero p,sub_zero]

#print axioms derivative_integrable
#print axioms integral_formula
#print axioms variance

theorem slope_odd (a u : ℝ) : slope a (-u) = -slope a u := by
  unfold Continuum.ChordEntropy.slope
  split
  · rw [Continuum.ChordEntropy.density_even]
    ring
  · rw [mul_neg,Real.sigmoid_neg,Real.sigmoid_neg]
    ring

theorem slope_nonneg (p : 0 < α) {u : ℝ} (h : u ≤ 0) : 0 ≤ slope α u := by
  unfold Continuum.ChordEntropy.slope
  split
  · exact mul_nonneg (neg_nonneg.mpr h) (Continuum.LogisticLaw.positive u)
  case isFalse e =>
    rcases lt_or_gt_of_ne e with a|a
    · apply div_nonneg (mul_nonneg p.le _) (sub_nonneg.mpr a.le)
      apply sub_nonneg.mpr
      exact Real.sigmoid_le_iff.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr a.le) (neg_nonneg.mpr h)])
    have l : sigmoid (α*u) ≤ sigmoid u := Real.sigmoid_le_iff.mpr (by
      nlinarith only [mul_nonneg (sub_nonneg.mpr a.le) (neg_nonneg.mpr h)])
    rw [show 1-α = -(α-1) by ring,div_neg,← neg_div]
    exact div_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos p.le (sub_nonpos.mpr l)))
      (sub_nonneg.mpr a.le)

theorem slope_nonpos (p : 0 < α) {u : ℝ} (h : 0 ≤ u) : slope α u ≤ 0 := by
  have k := slope_nonneg p (neg_nonpos.mpr h)
  rwa [slope_odd,neg_nonneg] at k

theorem density_positive (u : ℝ) : 0 < density u :=
  mul_pos (sigmoid_pos u) (sub_pos.mpr (sigmoid_lt_one u))

theorem derivative_nonneg (p : 0 < α) {x : ℝ} (h : x ∈ Ioo (0:ℝ) 1) (k : x ≤ 1/2) :
    0 ≤ deriv (entropy α) x := by
  let u := Continuum.LogisticLaw.logit x
  have v : sigmoid u = x := Continuum.LogisticLaw.inverse h
  have a : u ≤ 0 := Real.sigmoid_le_iff.mp (by rw [v,Real.sigmoid_zero]; simpa only [one_div] using k)
  have e := derivative_coordinate α u
  rw [v] at e
  exact nonneg_of_mul_nonneg_left (e.symm ▸ slope_nonneg p a) (density_positive u)

theorem derivative_nonpos (p : 0 < α) {x : ℝ} (h : x ∈ Ioo (0:ℝ) 1) (k : 1/2 ≤ x) :
    deriv (entropy α) x ≤ 0 := by
  let u := Continuum.LogisticLaw.logit x
  have v : sigmoid u = x := Continuum.LogisticLaw.inverse h
  have a : 0 ≤ u := Real.sigmoid_le_iff.mp (by rw [v,Real.sigmoid_zero]; simpa only [one_div] using k)
  have e := derivative_coordinate α u
  rw [v] at e
  apply le_of_mul_le_mul_right _ (density_positive u)
  rw [zero_mul,e]
  exact slope_nonpos p a

theorem entropy_half (α : ℝ) : entropy α (1/2) = log 2 := by
  unfold entropy
  split
  · rw [show (1:ℝ)-1/2 = 1/2 by norm_num,show (1:ℝ)/2 = 2⁻¹ by norm_num,log_inv]
    ring
  case isFalse e =>
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num,← two_mul,log_mul (by norm_num : (2:ℝ) ≠ 0)
      ((Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 1/2) _).ne'),log_rpow (by norm_num),
      show (1:ℝ)/2 = 2⁻¹ by norm_num,log_inv]
    field_simp [sub_ne_zero.mpr (Ne.symm e)]
    ring

theorem variation_left (p : 0 < α) :
    (∫ t in Ioc 0 (1/2), |deriv (entropy α) t|) = log 2 := by
  have e : (∫ t in Ioc 0 (1/2), |deriv (entropy α) t|) =
      ∫ t in Ioc 0 (1/2), deriv (entropy α) t := by
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc,← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioo (fun t h =>
      abs_of_nonneg (derivative_nonneg p ⟨h.1,h.2.trans (by norm_num)⟩ h.2.le))
  rw [e,integral_between p le_rfl (by norm_num) (by norm_num),entropy_half,zero p,sub_zero]

theorem variation_right (p : 0 < α) :
    (∫ t in Ioc (1/2) 1, |deriv (entropy α) t|) = log 2 := by
  have e : (∫ t in Ioc (1/2) 1, |deriv (entropy α) t|) =
      ∫ t in Ioc (1/2) 1, -(deriv (entropy α) t) := by
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc,← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioo (fun t h =>
      abs_of_nonpos (derivative_nonpos p ⟨(by norm_num : 0 < (1/2:ℝ)).trans h.1,h.2⟩ h.1.le))
  rw [e,integral_neg,integral_between p (by norm_num) (by norm_num) le_rfl,
    entropy_half,one p,zero_sub,neg_neg]

/-- The occupation test has total variation exactly twice its peak
value, independently of the Rényi order. -/
theorem total_variation (p : 0 < α) :
    (∫ t in Icc 0 1, |deriv (entropy α) t|) = 2*log 2 := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (derivative_interval p (a:=0) (c:=1/2) le_rfl (by norm_num) (by norm_num)).abs
    (derivative_interval p (a:=1/2) (c:=1) (by norm_num) (by norm_num) le_rfl).abs
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/2),
    intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ) ≤ 1),
    intervalIntegral.integral_of_le zero_le_one,variation_left p,variation_right p,
    setIntegral_congr_set Ioc_ae_eq_Icc] at h
  linarith

#print axioms slope_nonneg
#print axioms total_variation

end Lattice.InsertionTest
