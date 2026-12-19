module

public import Continuum.ChordPointTail

/-!
# Pointwise endpoint calibration

The subtraction at the origin and the half-period displacement control the
oscillatory integral at its actual radius, with a power error uniform in the
real field.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Real Topology intervalIntegral
open scoped Classical
open Continuum.ChordPhase Continuum.ChordProfile
namespace Continuum.ChordPoint

private theorem baseline (v : ℝ) {R d : ℝ} (p : 0 < R) (hd : 0 < d) :
    IntervalIntegrable (fun t => sin (R*t)/t * profile v 0) volume 0 d := by
  have m : Measurable (fun t => sin (R*t)/t * profile v 0) := by fun_prop
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hd.le).mpr
    (integral_bound hd.le m (M := R*(18*cost v)) ?_).1
  intro t ht
  rw [abs_mul,abs_div,abs_of_pos ht.1]
  have h : |sin (R*t)| / t ≤ R := by
    rw [div_le_iff₀ ht.1]
    exact abs_sin_le_abs.trans_eq (abs_of_pos (mul_pos p ht.1))
  exact mul_le_mul h (uniform_bound v 0) (abs_nonneg _) p.le

private theorem near_integral (v : ℝ) {R d : ℝ} (p : 0 < R) (hd : 0 < d) :
    |(∫ t in 0..d, osc v R t) - profile v 0 * (∫ t in 0..(R*d), sine t)|
      ≤ 80*cost v* √d := by
  have e : (∫ t in 0..d, sin (R*t)/t * profile v 0) =
      profile v 0 * (∫ t in 0..(R*d), sine t) := by
    rw [intervalIntegral.integral_mul_const,sine_scale hd.le p,mul_comm]
  have s := intervalIntegral.integral_sub (osc_integrable v p 0 d) (baseline v p hd)
  rw [e] at s
  rw [← s, intervalIntegral.integral_of_le hd.le,← Real.norm_eq_abs]
  have major : IntegrableOn (fun t : ℝ => 40*cost v*t^(-(1/2):ℝ)) (Ioc 0 d) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hd.le).mp
      ((intervalIntegrable_rpow' (r := -(1/2)) (by norm_num)).const_mul (40*cost v))
  refine (MeasureTheory.norm_integral_le_of_norm_le major ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs,osc,← mul_sub,abs_mul,abs_div,abs_of_pos ht.1]
    have h₁ : |sin (R*t)|/t ≤ 1/t :=
      div_le_div_of_nonneg_right (abs_sin_le_one _) ht.1.le
    have h₂ := holder v ht.1
    calc
      _ ≤ (1/t)*(40*cost v* √t) :=
        mul_le_mul h₁ h₂ (abs_nonneg _) (div_nonneg zero_le_one ht.1.le)
      _ = _ := by
        have q : √t/t = t^(-(1/2):ℝ) := by
          rw [sqrt_eq_rpow,show (-(1/2):ℝ) = (1/2)-1 by norm_num,
            rpow_sub ht.1,rpow_one]
        rw [← q]
        ring
  · rw [MeasureTheory.integral_const_mul,← intervalIntegral.integral_of_le hd.le,
      integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -(1/2))),
      show (-(1/2):ℝ)+1 = 1/2 by norm_num,zero_rpow (by norm_num : (1/2:ℝ) ≠ 0),
      sub_zero,← sqrt_eq_rpow]
    ring

private theorem unscaled_error (v : ℝ) {R d : ℝ} (p : 0 < R)
    (hd : 0 < d) (h₁ : d ≤ 1) :
    |(∫ t in 0..2, osc v R t) - (π/2)*profile v 0|
      ≤ 80*cost v* √d + 90*cost v/(R*d) + 40*cost v*(π/R)/d^3 := by
  let A := ∫ t in (0:ℝ)..d, osc v R t
  let B := ∫ t in d..(2:ℝ), osc v R t
  let P := profile v 0
  let J := ∫ t in 0..(R*d), sine t
  have adj := integral_add_adjacent_intervals (osc_integrable v p 0 d)
    (osc_integrable v p d 2)
  rw [← adj]
  change |A+B-(π/2)*P| ≤ _
  rw [show A+B-(π/2)*P = (A-P*J)+P*(J-π/2)+B by ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
  · rw [abs_mul]
    refine add_le_add (near_integral v p hd) ?_
    have k := mul_le_mul (uniform_bound v 0) (sine_mass (mul_pos p hd))
      (abs_nonneg _) (mul_nonneg (by norm_num) (positive v).le)
    exact k.trans_eq (by ring)
  · exact oscillation_tail v p hd h₁

private theorem power_error (v : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    |(∫ t in 0..2, osc v R t) - (π/2)*profile v 0| ≤
      330*cost v* R^(-(1/8):ℝ) := by
  have p : 0 < R := zero_lt_one.trans_le hR
  let d := R^(-(1/4):ℝ)
  have D : 0 < d := rpow_pos_of_pos p _
  have h₁ : d ≤ 1 := by
    exact (rpow_le_rpow_of_exponent_le hR (by norm_num : (-(1/4):ℝ) ≤ 0)).trans_eq
      (rpow_zero _)
  have fourth : d^4 = R⁻¹ := by
    dsimp [d]
    rw [← rpow_natCast,← rpow_mul p.le]
    norm_num [rpow_neg_one]
  have d4R : R*d^4 = 1 := by rw [fourth,mul_inv_cancel₀ p.ne']
  have d_small : d ≤ √d := by
    have q := mul_le_mul_of_nonneg_left h₁ D.le
    have t : d^2 ≤ d := by nlinarith only [q]
    have j := sqrt_le_sqrt t
    rw [sqrt_sq_eq_abs,abs_of_pos D] at j
    exact j
  have cubic : d^3 ≤ d := by
    have e := pow_le_pow_left₀ D.le h₁ 2
    have j := mul_le_mul_of_nonneg_left (show d^2 ≤ 1 by simpa using e) D.le
    nlinarith only [j]
  have eq1 : (1:ℝ)/(R*d) = d^3 := by
    rw [div_eq_iff (mul_ne_zero p.ne' D.ne')]
    calc
      _ = R*d^4 := d4R.symm
      _ = _ := by ring
  have eq3 : (1:ℝ)/(R*d^3) = d := by
    rw [div_eq_iff (mul_ne_zero p.ne' (pow_ne_zero _ D.ne'))]
    calc
      _ = R*d^4 := d4R.symm
      _ = _ := by ring
  have eqsqrt : √d = R^(-(1/8):ℝ) := by
    rw [sqrt_eq_rpow]
    dsimp [d]
    rw [← rpow_mul p.le]
    norm_num
  refine (unscaled_error v p D h₁).trans ?_
  have G := positive v
  have g₁ : (90*cost v)/(R*d) ≤ 90*cost v* √d := by
    rw [div_eq_mul_inv,← one_div,eq1]
    exact mul_le_mul_of_nonneg_left (cubic.trans d_small) (by positivity)
  have g₃ : 40*cost v*(π/R)/d^3 ≤ 160*cost v* √d := by
    have q : 40*cost v*(π/R)/d^3 = 40*cost v*π*(1/(R*d^3)) := by ring
    rw [q,eq3]
    calc
      _ ≤ 40*cost v*π* √d := mul_le_mul_of_nonneg_left d_small
        (mul_nonneg (mul_nonneg (by norm_num) G.le) pi_pos.le)
      _ ≤ 40*cost v*4* √d := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left pi_lt_four.le (by positivity)) (sqrt_nonneg _)
      _ = _ := by ring
  rw [← eqsqrt]
  exact (add_le_add (add_le_add le_rfl g₁) g₃).trans_eq (by ring)

/-- The endpoint contribution converges at every radius, uniformly at polynomial
cost in the field. No radius averaging appears in the conclusion. -/
theorem estimate : ∃ k C : ℝ, 0 < k ∧ 0 ≤ C ∧ ∀ (v R : ℝ), 1 ≤ R →
      |IntervalOscillation.boundary v R - ChordProfile.correction v| ≤
        C * (1+|v|+v^2) * R^(-k) := by
  refine ⟨1/8, (2/π^2)*330, by norm_num, by positivity, ?_⟩
  intro v R hR
  have p := zero_lt_one.trans_le hR
  rw [boundary_integral v p,ChordProfile.value v,
    show (1/π)*profile v 0 = (2/π^2)*((π/2)*profile v 0) by field_simp,
    ← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2/π^2)]
  refine (mul_le_mul_of_nonneg_left (power_error v hR) (by positivity)).trans_eq ?_
  unfold cost
  ring

#print axioms estimate

end Continuum.ChordPoint
