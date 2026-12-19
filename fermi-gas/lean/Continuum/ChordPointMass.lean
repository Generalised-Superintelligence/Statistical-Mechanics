module

public import Continuum.ChordPointProfile

/-!
# The truncated sine integral

The positive-ray oscillatory normalization is determined with a quantitative
tail estimate. Only ordinary finite interval integrals and the integrable
cosine difference are needed.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Real Topology intervalIntegral
open scoped Classical
namespace Continuum.ChordPoint

def sine (x : ℝ) := sin x / x

theorem sine_bound (x : ℝ) : |sine x| ≤ 1 := by
  by_cases h : x = 0
  · simp [sine,h]
  rw [sine,abs_div,div_le_iff₀ (abs_pos.mpr h),one_mul]
  exact abs_sin_le_abs

private theorem sine_integrable {a b : ℝ} (h : a ≤ b) :
    IntervalIntegrable sine volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr
    (integral_bound h (by unfold sine; fun_prop) (fun x _ => sine_bound x)).1

theorem sine_tail {a b : ℝ} (ha : 0 < a) (h : a ≤ b) :
    |∫ x in a..b, sine x| ≤ 3/a := by
  have hb := ha.trans_le h
  have pos : ∀ x ∈ uIcc a b, 0 < x := by
    rw [uIcc_of_le h]
    exact fun x hx => ha.trans_le hx.1
  have hu : ∀ x ∈ uIcc a b, HasDerivAt (fun y : ℝ => y⁻¹) (-(x^2)⁻¹) x :=
    fun x hx => hasDerivAt_inv (pos x hx).ne'
  have hv : ∀ x ∈ uIcc a b, HasDerivAt (fun y : ℝ => -cos y) (sin x) x := by
    intro x _
    simpa only [Pi.neg_def,neg_neg] using (hasDerivAt_cos x).neg
  have c : ContinuousOn (fun x : ℝ => (x^2)⁻¹) (uIcc a b) :=
    (continuousOn_id.pow 2).inv₀ (fun x hx => pow_ne_zero _ (pos x hx).ne')
  have i : IntervalIntegrable (fun x : ℝ => (x^2)⁻¹) volume a b := c.intervalIntegrable
  have ui : IntervalIntegrable (fun x : ℝ => -(x^2)⁻¹) volume a b := i.neg
  have vi : IntervalIntegrable sin volume a b := continuous_sin.intervalIntegrable _ _
  have ibp := integral_mul_deriv_eq_deriv_mul hu hv ui vi
  have integral_inv_sq : (∫ x in a..b, (x^2)⁻¹) = a⁻¹-b⁻¹ := by
    have q := integral_eq_sub_of_hasDerivAt hu ui
    rw [intervalIntegral.integral_neg] at q
    linarith
  let F := fun x : ℝ => (-(x^2)⁻¹)*(-cos x)
  have m : |∫ x in a..b, F x| ≤ a⁻¹-b⁻¹ := by
    rw [intervalIntegral.integral_of_le h,← Real.norm_eq_abs,
      ← integral_inv_sq,intervalIntegral.integral_of_le h]
    refine norm_integral_le_of_norm_le
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le h).mp i) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs]
    dsimp [F]
    rw [neg_mul_neg,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (x^2)⁻¹)]
    exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
  have e : (∫ x in a..b, sine x) =
      b⁻¹*(-cos b) - a⁻¹*(-cos a) - ∫ x in a..b, F x := by
    simpa only [sine,div_eq_mul_inv,mul_comm (sin _),F] using ibp
  rw [e]
  have A : |a⁻¹*(-cos a)| ≤ a⁻¹ := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr ha),abs_neg]
    exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
  have B : |b⁻¹*(-cos b)| ≤ b⁻¹ := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hb),abs_neg]
    exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
  have k := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add B A)) m)
  rw [show (3:ℝ)/a = 3*a⁻¹ by ring]
  linarith only [k, inv_nonneg.mpr ha.le]

private theorem sine_scale_identity (R : ℝ) (p : 0 < R) (t : ℝ) :
    sin (R*t)/t = R * sine (t*R) := by
  unfold sine
  rw [mul_comm R t]
  by_cases h : t = 0
  · simp [h]
  field_simp

theorem sine_scale {a R : ℝ} (_ha : 0 ≤ a) (p : 0 < R) :
    (∫ t in 0..a, sin (R*t)/t) = ∫ t in 0..(R*a), sine t := by
  have q := integral_comp_mul_right (a := (0:ℝ)) (b := a) sine p.ne'
  rw [zero_mul,smul_eq_mul] at q
  simp_rw [sine_scale_identity R p]
  rw [intervalIntegral.integral_const_mul, q,
    ← mul_assoc,mul_inv_cancel₀ p.ne',one_mul,mul_comm a R]

private theorem kernel_inner {t : ℝ} (ht : 0 < t) :
    (∫ u in Ioc (1:ℝ) 2, sin (u*t)/t) = CosineAverage.kernel t := by
  rw [MeasureTheory.integral_div,← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),
    integral_comp_mul_right sin ht.ne',integral_sin,smul_eq_mul,CosineAverage.kernel]
  field_simp

private theorem kernel_tail {a : ℝ} (ha : 0 < a) :
    |∫ t in Ioi a, CosineAverage.kernel t| ≤ 2/a := by
  have h : IntegrableOn (fun t : ℝ => (t^2)⁻¹) (Ioi a) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) ha).congr_fun
      (fun x hx => ?_) measurableSet_Ioi
    change x ^ (-2 : ℝ) = (x^2)⁻¹
    rw [rpow_neg (ha.trans hx).le,rpow_two]
  have i : ∫ t in Ioi a, (t^2)⁻¹ = a⁻¹ := by
    have e : (∫ t : ℝ in Ioi a, t ^ (-2 : ℝ)) = a⁻¹ := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) ha]
      norm_num [rpow_neg_one]
    rw [← e]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change (x^2)⁻¹ = x ^ (-2 : ℝ)
    rw [rpow_neg (ha.trans hx).le,rpow_two]
  rw [← Real.norm_eq_abs]
  refine (MeasureTheory.norm_integral_le_of_norm_le (h.const_mul 2) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs,CosineAverage.kernel,abs_div,abs_of_nonneg (sq_nonneg t),div_eq_mul_inv]
    have B : |cos t - cos (2*t)| ≤ 2 := (abs_sub _ _).trans (by
      linarith [abs_cos_le_one t,abs_cos_le_one (2*t)])
    exact mul_le_mul_of_nonneg_right B (by positivity)
  · rw [MeasureTheory.integral_const_mul,i,div_eq_mul_inv]

/-- The error in replacing a finite sine integral by its limiting mass. -/
theorem sine_mass {a : ℝ} (ha : 0 < a) :
    |(∫ t in 0..a, sine t) - π/2| ≤ 5/a := by
  let f := fun (p : ℝ × ℝ) => sin (p.1*p.2)/p.2
  let mu := volume.restrict (Ioc (1:ℝ) 2)
  let nu := volume.restrict (Ioc (0:ℝ) a)
  have mf : Measurable f := by unfold f; fun_prop
  have h₁ : Integrable (fun _ : ℝ => (2:ℝ)) mu := integrableOn_const measure_Ioc_lt_top.ne
  have h₂ : Integrable (fun _ : ℝ => (1:ℝ)) nu := integrableOn_const measure_Ioc_lt_top.ne
  have joint : Integrable f (mu.prod nu) := by
    refine (h₁.mul_prod h₂).mono' mf.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (s := Ioc (1:ℝ) 2) (μ := volume) measurableSet_Ioc),
      Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (s := Ioc (0:ℝ) a) (μ := volume) measurableSet_Ioc)] with x hx hy
    have p : 0 < x.1 := zero_lt_one.trans hx.1
    rw [Real.norm_eq_abs, show f x = sin (x.1*x.2)/x.2 by rfl,
      abs_div,abs_of_pos hy.1]
    change |sin (x.1*x.2)| / x.2 ≤ 2*1
    rw [div_le_iff₀ hy.1]
    exact abs_sin_le_abs.trans (by
      rw [abs_of_pos (mul_pos p hy.1),mul_one]
      exact mul_le_mul_of_nonneg_right hx.2 hy.1.le)
  let I := ∫ t in 0..a, sine t
  let G := fun u : ℝ => ∫ t in Ioc 0 a, sin (u*t)/t
  have mG : Measurable G := mf.stronglyMeasurable.integral_prod_right'.measurable
  have iG : IntegrableOn G (Ioc 1 2) := joint.integral_prod_left
  have same : (∫ u in Ioc 1 2, G u) = ∫ t in Ioc 0 a, CosineAverage.kernel t := by
    rw [show (∫ u in Ioc 1 2, G u) = ∫ u, ∫ t, f (u,t) ∂nu ∂mu by rfl,
      integral_integral_swap (f := fun u t => f (u,t)) joint]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    exact kernel_inner ht.1
  have dev (u : ℝ) (hu : u ∈ Ioc (1:ℝ) 2) :
      |G u-I| ≤ 3/a := by
    have p : 0 < u := zero_lt_one.trans hu.1
    have L : a ≤ u*a := by nlinarith [mul_nonneg (sub_nonneg.mpr hu.1.le) ha.le]
    have g : G u = ∫ x in 0..(u*a), sine x := by
      unfold G
      rw [← intervalIntegral.integral_of_le ha.le,sine_scale ha.le p]
    rw [g]
    have adj := integral_add_adjacent_intervals (sine_integrable ha.le) (sine_integrable L)
    change |(∫ x in 0..(u*a), sine x) - (∫ x in 0..a, sine x)| ≤ _
    rw [← adj,add_sub_cancel_left]
    exact sine_tail ha L
  have D := (integral_bound (by norm_num : (1:ℝ) ≤ 2)
    (mG.sub measurable_const) (fun u hu => dev u hu)).2
  change |∫ u in Ioc (1:ℝ) 2, G u-I| ≤ _ at D
  rw [integral_sub iG (integrableOn_const measure_Ioc_lt_top.ne),same,setIntegral_const,
    volume_real_Ioc,show max ((2:ℝ)-1) 0 = 1 by norm_num,smul_eq_mul,one_mul,
    show (2:ℝ)-1 = 1 by norm_num,mul_one] at D
  have K := CosineAverage.integral_kernel
  rw [← Ioc_union_Ioi_eq_Ioi ha.le,
     setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
       CosineAverage.integrable_kernel.integrableOn CosineAverage.integrable_kernel.integrableOn] at K
  change |I - π/2| ≤ _
  rw [← K]
  let Q := ∫ t in Ioc 0 a, CosineAverage.kernel t
  let T := ∫ t in Ioi a, CosineAverage.kernel t
  change |I - (Q+T)| ≤ _
  rw [show I-(Q+T) = (I-Q)-T by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_sub_comm I Q]
  have u := kernel_tail ha
  change |Q-I| ≤ 3/a at D
  change |T| ≤ 2/a at u
  exact (add_le_add D u).trans_eq (by ring)

end Continuum.ChordPoint
