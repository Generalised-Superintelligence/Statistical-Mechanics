module

public import Continuum.CauchyRay
public import Continuum.RayDeficit

/-!
# A Cauchy cutoff and the sharp ray cutoff

The difference of their kernels has zero first moment by inversion
in the unit point. Thus the two cutoffs give the same finite part.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology ProbabilityTheory Set
open scoped RealInnerProductSpace
open Continuum.RayDeficit
namespace Continuum.SoftCutoff

def soft (t : ℝ) := (1+t^2)⁻¹
def hard (t : ℝ) := (Ioi 1).indicator (fun s : ℝ => (s^2)⁻¹) t
def gap (t : ℝ) := soft t - hard t

theorem measurable : Measurable gap :=
  (show Measurable soft by unfold soft; fun_prop).sub
    ((measurable_id.pow_const 2).inv.indicator measurableSet_Ioi)

theorem small {t : ℝ} (h : t ≤ 1) : gap t = soft t := by
  simp [gap,hard,h.not_gt]

theorem large {t : ℝ} (h : 1 < t) : gap t = -soft t / t^2 := by
  have p := zero_lt_one.trans h
  rw [gap,hard,indicator_of_mem (show t ∈ Ioi (1:ℝ) from h)]
  unfold soft
  field_simp
  ring

theorem first {t : ℝ} (p : 0 < t) : t * |gap t| ≤ soft t := by
  have s : 0 ≤ soft t := by unfold soft; positivity
  rcases lt_or_ge 1 t with h|h
  · rw [large h,abs_div,abs_neg,abs_of_nonneg s,abs_of_pos (sq_pos_of_pos p),
      ← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos p),mul_comm t]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ h.le (by decide)) s
  rw [small h,abs_of_nonneg s]
  exact mul_le_of_le_one_left s h

theorem second {t : ℝ} (p : 0 < t) : t^2 * |gap t| ≤ soft t := by
  have s : 0 ≤ soft t := by unfold soft; positivity
  rcases lt_or_ge 1 t with h|h
  · rw [large h,abs_div,abs_neg,abs_of_nonneg s,abs_of_pos (sq_pos_of_pos p),
      mul_div_cancel₀ _ (sq_pos_of_pos p).ne']
  rw [small h,abs_of_nonneg s]
  exact mul_le_of_le_one_left s (pow_le_one₀ p.le h)

theorem inverse {t : ℝ} (p : 0 < t) (h : t ≠ 1) :
    (t^2)⁻¹ * (t⁻¹ * gap t⁻¹) = -(t*gap t) := by
  rcases h.lt_or_gt with m|m
  · rw [small m.le,large (one_lt_inv₀ p |>.mpr m)]
    unfold soft
    field_simp
    ring
  rw [large m,small (inv_le_one_of_one_le₀ m.le)]
  unfold soft
  field_simp
  ring

theorem first_integrable : IntegrableOn (fun t => t*gap t) (Ioi 0) := by
  refine integrable_inv_one_add_sq.integrableOn.mono'
    (measurable_id.mul measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t p
  change 0 < t at p
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos p]
  exact first p

theorem cancellation : (∫ t in Ioi (0:ℝ), t*gap t) = 0 := by
  let f := fun t => t*gap t
  have m := integral_comp_rpow_Ioi f (p := -1) (by norm_num)
  have a : (∫ t in Ioi (0:ℝ), -f t) = ∫ t in Ioi (0:ℝ), f t := by
    refine Eq.trans ?_ m
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (show ∀ᵐ t : ℝ, t ≠ 1 by simp [ae_iff])] with t p u
    change 0 < t at p
    simp only [f,abs_neg,abs_one,one_mul,sub_eq_add_neg,show (-1:ℝ) + -1 = -2 by norm_num,
      rpow_neg p.le,rpow_two,rpow_one,smul_eq_mul,inverse p u]
  rw [integral_neg] at a
  change (∫ t in Ioi (0:ℝ), f t) = 0
  linarith only [a]

def average (D : ℝ → ℝ) (R : ℝ) :=
  ∫ t in Ioi (0:ℝ), (R*D (t/R)) * soft t

variable {D : ℝ → ℝ} {B V C R : ℝ} (m : Measurable D)
    (b : ∀ t, 0 < t → |D t| ≤ B)
    (q : ∀ t, 0 < t → |D t - t*V| ≤ C*t^2) (p : 0 < R)

include m b p in
theorem finite :
    IntegrableOn (fun t => (R*D (t/R)) * soft t) (Ioi 0) := by
  refine (integrable_inv_one_add_sq.integrableOn.const_mul (R*B)).mono'
    ((measurable_const.mul (m.comp (measurable_id.div_const R))).mul
      (show Measurable soft by unfold soft; fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h
  have w : 0 ≤ soft t := by unfold soft; positivity
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg w,abs_mul,abs_of_pos p]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (b _ (div_pos h p)) p.le) w

include q p in
theorem error {t : ℝ} (h : 0 < t) :
    |(R*D (t/R) - V*t)*gap t| ≤ (C/R)*soft t := by
  have c : 0 ≤ C := by simpa only [one_pow,mul_one] using
    (abs_nonneg _).trans (q 1 zero_lt_one)
  have e := mul_le_mul_of_nonneg_left (q _ (div_pos h p)) p.le
  rw [show R*|D (t/R) - t/R*V| = |R*D (t/R) - V*t| by
    rw [← abs_of_pos p,← abs_mul,abs_of_pos p,mul_sub,show R*(t/R*V) = V*t by field_simp],
    show R*(C*(t/R)^2) = C/R*t^2 by field_simp] at e
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right e (abs_nonneg _)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (second h) (by positivity))

include m b q p in
theorem comparison :
    |average D R - ∫ t in Ioi (1/R), D t / t^2| ≤ C/R*(π/2) := by
  let f := fun t => R*D (t/R)
  let E := fun t => (f t - V*t)*gap t
  have a : IntegrableOn E (Ioi 0) := by
    have j : Measurable f := measurable_const.mul (m.comp (measurable_id.div_const _))
    refine (integrable_inv_one_add_sq.integrableOn.const_mul (C/R)).mono'
      ((j.sub (measurable_const.mul measurable_id)).mul measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h
    rw [Real.norm_eq_abs]
    exact error q p h
  have h := finite m b p
  have l := first_integrable.const_mul V
  have eq : (fun t => f t*soft t - (E t + V*(t*gap t))) =
      (Ioi (1:ℝ)).indicator (fun t => R*D (t/R)/t^2) := by
    funext t
    by_cases j : 1 < t <;> simp [f,E,gap,hard,indicator,j,div_eq_mul_inv] <;> ring
  have w := integral_sub h (a.add l)
  simp only [Pi.add_apply] at w
  rw [integral_add a l,integral_const_mul,cancellation,mul_zero,add_zero] at w
  change (∫ t in Ioi (0:ℝ), f t*soft t - (E t + V*(t*gap t))) = average D R - _ at w
  rw [eq,integral_indicator measurableSet_Ioi,Measure.restrict_restrict_of_subset
    (Ioi_subset_Ioi zero_le_one),dilation_cutoff D p R,div_self p.ne',one_mul] at w
  rw [show average D R - (∫ t in Ioi (1/R), D t / t^2) = ∫ t in Ioi 0, E t by linarith only [w],
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae a.norm
    (integrable_inv_one_add_sq.integrableOn.const_mul (C/R)) ?_).trans (le_of_eq ?_))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h
    rw [Real.norm_eq_abs]
    exact error q p h
  rw [integral_const_mul,integral_Ioi_inv_one_add_sq,arctan_zero,sub_zero]

include m b q in
theorem expansion (h : 1 ≤ R) :
    |average D R - (V*log R + finitePart D V)| ≤ (π/2+1)*C/R := by
  have u := scaled_cutoff_error m b (slope := V) (C := C) (fun t a => q t a.1) h
  rw [sub_sub] at u
  exact (abs_sub_le _ _ _).trans ((add_le_add
    (comparison m b q (zero_lt_one.trans_le h)) u).trans_eq (by ring))

include m b p in
theorem whole (even : ∀ t, D (-t) = D t) :
    R * (∫ t, D (t/R) ∂CauchyRay.law) = (2/π) * average D R := by
  let f := fun t => (R*D (t/R))*soft t
  have j : Integrable f := by
    refine (integrable_inv_one_add_sq.const_mul (R*B)).mono'
      ((measurable_const.mul (m.comp (measurable_id.div_const R))).mul
        (show Measurable soft by unfold soft; fun_prop)).aestronglyMeasurable ?_
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff]] with t h
    have w : 0 ≤ soft t := by unfold soft; positivity
    have y : |D (t/R)| ≤ B := by
      rcases h.lt_or_gt with q|q
      · rw [← even (t/R)]
        exact b _ (neg_pos.mpr (div_neg_of_neg_of_pos q p))
      exact b _ (div_pos q p)
    unfold f
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg w,abs_mul,abs_of_pos p]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left y p.le) w
  have z := integral_comp_neg_Ioi 0 f
  simp only [f,neg_div,even,soft,neg_sq,neg_zero] at z
  have e : (∫ t, f t) = 2*average D R := by
    rw [← integral_add_compl (s := Iic 0) measurableSet_Iic j,compl_Iic,two_mul]
    exact congrArg (· + average D R) z.symm
  rw [CauchyRay.formula,← integral_const_mul]
  have a (x : ℝ) : R * (CauchyRay.pdf x • D (x/R)) = π⁻¹*f x := by
    simp only [CauchyRay.pdf,smul_eq_mul,f,soft]
    ring
  simp_rw [a]
  rw [integral_const_mul,e]
  ring

end Continuum.SoftCutoff
