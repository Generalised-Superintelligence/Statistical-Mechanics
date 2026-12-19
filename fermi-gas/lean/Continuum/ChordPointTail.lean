module

public import Continuum.ChordPointMass

/-! Cancellation in the portion of the endpoint integral away from zero. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Real Topology intervalIntegral
open scoped Classical
open Continuum.ChordPhase Continuum.ChordProfile
namespace Continuum.ChordPoint

def amplitude (v t : ℝ) := profile v t / t

def osc (v R t : ℝ) := sin (R*t)/t * profile v t

private theorem fieldpos (v : ℝ) : 0 ≤ cost v := (positive v).le

theorem osc_measurable (v R : ℝ) : Measurable (osc v R) := by
  unfold osc
  exact (show Measurable (fun x => sin (R*x)/x) from by fun_prop).mul (profile_measurable v)

theorem oscillatory_bound (v : ℝ) {R : ℝ} (hR : 0 < R) (t : ℝ) :
    |osc v R t| ≤ R * (18*cost v) := by
  have k : |sin (R*t)/t| ≤ R := by
    by_cases h : t = 0
    · simp [h,hR.le]
    rw [abs_div,div_le_iff₀ (abs_pos.mpr h)]
    exact abs_sin_le_abs.trans_eq (by rw [abs_mul,abs_of_pos hR])
  rw [osc,abs_mul]
  exact mul_le_mul k (uniform_bound v t) (abs_nonneg _) hR.le

theorem osc_integrable (v : ℝ) {R : ℝ} (p : 0 < R) (a b : ℝ) :
    IntervalIntegrable (osc v R) volume a b := by
  have h (c d : ℝ) (hc : c ≤ d) :
      IntervalIntegrable (osc v R) volume c d :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hc).mpr
      (integral_bound hc (osc_measurable v R)
        (fun x _ => oscillatory_bound v p x)).1
  rcases le_total a b with e|e
  · exact h a b e
  · exact (h b a e).symm

theorem osc_eq (v R t : ℝ) : osc v R t = sin (R*t) * amplitude v t := by
  unfold osc amplitude
  ring

private theorem cube_le_self {d : ℝ} (p : 0 < d) (h : d ≤ 1) : d^3 ≤ d := by
  have q := pow_le_pow_left₀ p.le h 2
  have k := mul_le_mul_of_nonneg_left (show d^2 ≤ 1 by simpa using q) p.le
  nlinarith only [k]

theorem osc_far_bound (v R : ℝ) {d t : ℝ} (p : 0 < d) (h : d ≤ 1) (ht : d ≤ t) :
    |osc v R t| ≤ 18*cost v/d^3 := by
  have hpos := p.trans_le ht
  rw [osc_eq,abs_mul,amplitude,abs_div,abs_of_pos hpos]
  have P : 0 ≤ 18*cost v := mul_nonneg (by norm_num) (fieldpos v)
  calc
    _ ≤ 1 * (18*cost v/t) := mul_le_mul (abs_sin_le_one _)
      (div_le_div_of_nonneg_right (uniform_bound v t) hpos.le) (by positivity) zero_le_one
    _ ≤ 18*cost v/d := by rw [one_mul]; exact div_le_div_of_nonneg_left P p ht
    _ ≤ _ := div_le_div_of_nonneg_left P (pow_pos p _) (cube_le_self p h)

theorem amplitude_modulus (v : ℝ) {d x y : ℝ} (p : 0 < d) (h : d ≤ 1)
    (hx : d ≤ x) (hy : d ≤ y) :
    |amplitude v x - amplitude v y| ≤ 28*cost v* |x-y|/d^3 := by
  have X := p.trans_le hx
  have Y := p.trans_le hy
  have D₂ : d^2 ≤ x*y := by
    rw [pow_two]
    exact mul_le_mul hx hy p.le X.le
  have D₃ : d^3 ≤ x*y*x := by
    rw [pow_succ]
    exact mul_le_mul D₂ hx p.le (mul_nonneg X.le Y.le)
  -- The second denominator needs only two powers of the cutoff.
  have d3y : d^3 ≤ x*y := by
    have e := mul_le_mul_of_nonneg_right h (sq_nonneg d)
    exact (show d^3 ≤ d^2 by nlinarith only [e]).trans D₂
  rw [amplitude,amplitude,show profile v x/x - profile v y/y =
    (profile v x-profile v y)/x + profile v y*(1/x-1/y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos X,abs_mul,show 1/x-1/y = (y-x)/(x*y) by field_simp,
    abs_div,abs_of_pos (mul_pos X Y),abs_sub_comm y x]
  have V₁ : 0 ≤ 10*cost v* |x-y| :=
    mul_nonneg (mul_nonneg (by norm_num) (fieldpos v)) (abs_nonneg _)
  have V₂ : 0 ≤ 18*cost v* |x-y| :=
    mul_nonneg (mul_nonneg (by norm_num) (fieldpos v)) (abs_nonneg _)
  have E₁ : |profile v x - profile v y|/x ≤ 10*cost v* |x-y|/d^3 := by
    refine (div_le_div_of_nonneg_right (profile_modulus v X Y) X.le).trans ?_
    rw [div_div]
    exact div_le_div_of_nonneg_left V₁ (pow_pos p _) D₃
  have E₂ : |profile v y| * (|x-y|/(x*y)) ≤ 18*cost v* |x-y|/d^3 := by
    refine (mul_le_mul_of_nonneg_right (uniform_bound v y) (by positivity)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left V₂ (pow_pos p _) d3y
  exact (add_le_add E₁ E₂).trans_eq (by ring)

theorem boundary_integral (v : ℝ) {R : ℝ} (p : 0 < R) :
    IntervalOscillation.boundary v R = (2/π^2) * ∫ t in 0..2, osc v R t := by
  have zero (t : ℝ) (h : 2 < t) : osc v R t = 0 := by
    simp only [osc,cutoff v h,mul_zero]
  have big : IntegrableOn (osc v R) (Ioi 2) :=
    integrableOn_zero.congr_fun (fun t h => (zero t h).symm) measurableSet_Ioi
  have small := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 2)).mp
    (osc_integrable v p 0 2)
  have j : (∫ t in Ioi 2, osc v R t) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero (fun t h => zero t h)
  unfold IntervalOscillation.boundary
  change (2/π^2) * (∫ t in Ioi 0, osc v R t) = _
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 2),
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi small big,
    j,add_zero,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2)]

/-- Shift the amplitude by a half-period. The sign of the sine reverses. -/
theorem oscillation_tail (v : ℝ) {R d : ℝ} (p : 0 < R)
    (hd : 0 < d) (h₁ : d ≤ 1) :
    |∫ t in d..2, osc v R t| ≤ 40*cost v*(π/R)/d^3 := by
  let h := π/R
  have hp : 0 < h := by unfold h; positivity
  have hh : d ≤ 2 := by linarith
  have shifted (t : ℝ) : osc v R (t+h) = -sin (R*t)*amplitude v (t+h) := by
    rw [osc_eq,show R*(t+h)=R*t+π by dsimp [h]; field_simp, sin_add_pi]
  have rev := integral_comp_add_right (a := d) (b := (2:ℝ)) (osc v R) h
  have last : (∫ t in 2..(2+h), osc v R t) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    simp only [osc,cutoff v ht.1,mul_zero]
  have first := integral_add_adjacent_intervals
    (osc_integrable v p d (d+h)) (osc_integrable v p (d+h) (2+h))
  have second := integral_add_adjacent_intervals (osc_integrable v p d 2)
    (osc_integrable v p 2 (2+h))
  rw [last,add_zero] at second
  have hf : Measurable (fun t => osc v R (t+h)) :=
    (osc_measurable v R).comp (measurable_id.add measurable_const)
  have ih : IntervalIntegrable (fun t => osc v R (t+h)) volume d 2 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hh).mpr
      (integral_bound hh hf (fun t _ => oscillatory_bound v p (t+h))).1
  have add := intervalIntegral.integral_add (osc_integrable v p d 2) ih
  let A := ∫ t in d..(2:ℝ), osc v R t
  let B := ∫ t in d..(d+h), osc v R t
  let C := ∫ t in d..(2:ℝ), osc v R t + osc v R (t+h)
  have id : 2*A = B+C := by
    dsimp [A,B,C]
    linarith only [rev,first,second,add]
  have Bbound : |B| ≤ 18*cost v*h/d^3 := by
    dsimp [B]
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine ((integral_bound (by linarith) (osc_measurable v R)
      (fun t (ht : t ∈ Ioc d (d+h)) => osc_far_bound v R hd h₁ ht.1.le)).2).trans_eq ?_
    ring
  have Cbound : |C| ≤ 56*cost v*h/d^3 := by
    dsimp [C]
    rw [intervalIntegral.integral_of_le hh]
    have u (t : ℝ) (ht : t ∈ Ioc d 2) :
        |osc v R t + osc v R (t+h)| ≤ 28*cost v*h/d^3 := by
      rw [shifted,osc_eq,show sin (R*t)*amplitude v t +
        -sin (R*t)*amplitude v (t+h) = sin (R*t)*(amplitude v t-amplitude v (t+h)) by ring,
        abs_mul]
      have z := amplitude_modulus v hd h₁ ht.1.le (show d ≤ t+h by linarith [ht.1])
      rw [show t-(t+h) = -h by ring,abs_neg,abs_of_pos hp] at z
      exact (mul_le_mul (abs_sin_le_one _) z (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    refine ((integral_bound hh ((osc_measurable v R).add hf) u).2).trans ?_
    have z : 0 ≤ 28*cost v*h/d^3 :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (fieldpos v)) hp.le) (pow_nonneg hd.le _)
    calc
      _ ≤ (28*cost v*h/d^3)*2 := mul_le_mul_of_nonneg_left (by linarith) z
      _ = _ := by ring
  have k : |2*A| ≤ 18*cost v*h/d^3 + 56*cost v*h/d^3 := by
    rw [id]
    exact (abs_add_le _ _).trans (add_le_add Bbound Cbound)
  rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] at k
  have z : 0 ≤ cost v*h/d^3 :=
    div_nonneg (mul_nonneg (fieldpos v) hp.le) (pow_nonneg hd.le _)
  have k' : 2* |A| ≤ 74*(cost v*h/d^3) := k.trans_eq (by ring)
  change |A| ≤ 40*cost v*h/d^3
  calc
    _ ≤ 40*(cost v*h/d^3) := by linarith only [k',z]
    _ = _ := by ring

end Continuum.ChordPoint
