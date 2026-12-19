module

public import Continuum.LogisticCoordinate
public import Continuum.LogisticWindow
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Differentiability and decay of entropy and variance in logistic coordinates
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Real
open Continuum.LogisticLaw (density)
open Continuum.RenyiMean (profile)
open Continuum.FermiSum (soft filled)
namespace Continuum.ChordEntropy

def tailWeight (b : ℝ) (n : ℕ) (u : ℝ) := |u|^n * exp (-b*|u|)

theorem weight_integrable {b : ℝ} (p : 0 < b) (n : ℕ) :
    Integrable (tailWeight b n) := by
  have k := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n:ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) zero_lt_one p
  have h : IntegrableOn (tailWeight b n) (Ioi 0) := by
    refine k.congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [mem_Ioi] at hx
    simp [tailWeight,abs_of_pos hx,Real.rpow_natCast]
  have v := h.comp_neg
  rw [neg_Ioi,neg_zero,show (fun x => tailWeight b n (-x)) = tailWeight b n from
    funext (fun x => by simp [tailWeight])] at v
  have w := (integrableOn_congr_set_ae Iio_ae_eq_Iic).mp v
  exact integrableOn_univ.mp (by simpa only [Iic_union_Ioi] using w.union h)

theorem weight_limit {b : ℝ} (p : 0 < b) (n : ℕ) {l : Filter ℝ}
    (h : Tendsto abs l atTop) : Tendsto (tailWeight b n) l (𝓝 0) := by
  have k := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) b p).comp h
  convert k using 1
  funext x
  simp [tailWeight,Function.comp_apply,Real.rpow_natCast]

theorem finite_moment {f : ℝ → ℝ} {C b : ℝ} (p : 0 < b)
    (m : Measurable f) (h : ∀ u, |f u| ≤ C*exp (-b*|u|)) (n : ℕ) :
    Integrable (fun u => f u * u^n) := by
  refine ((weight_integrable p n).const_mul C).mono'
    (m.mul (measurable_id.pow_const n)).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_pow,tailWeight,mul_comm (|u|^n),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h u) (pow_nonneg (abs_nonneg _) _)

theorem density_even (u : ℝ) : density (-u) = density u := by
  rw [density,Real.sigmoid_neg,sub_sub_cancel,density,mul_comm]

theorem sigmoid_tail (u : ℝ) :
    sigmoid (-u) ≤ exp (-u) := by
  rw [← Real.sigmoid_mul_rexp_neg]
  exact mul_le_of_le_one_left (exp_nonneg _) (sigmoid_le_one _)

theorem density_bound (u : ℝ) :
    |density u| ≤ exp (-|u|) := by
  rw [abs_of_nonneg (LogisticLaw.positive u)]
  rcases le_total 0 u with h|h
  · rw [density,← Real.sigmoid_neg,abs_of_nonneg h]
    exact (mul_le_of_le_one_left (sigmoid_nonneg _) (sigmoid_le_one _)).trans
      (sigmoid_tail u)
  rw [← density_even u,density,← Real.sigmoid_neg,abs_of_nonpos h]
  exact (mul_le_of_le_one_left (sigmoid_nonneg _) (sigmoid_le_one _)).trans
    (by simpa using sigmoid_tail (-u))

theorem density_derivative (u : ℝ) :
    HasDerivAt density (density u * (1-2*sigmoid u)) u := by
  unfold density
  convert (Real.hasDerivAt_sigmoid u).mul ((hasDerivAt_const u (1:ℝ)).sub
    (Real.hasDerivAt_sigmoid u)) using 1; simp [Pi.sub_apply]; ring

theorem soft_derivative (a u : ℝ) :
    HasDerivAt (soft a) (-a * sigmoid (-a*u)) u := by
  unfold soft BoseSum.heat
  have e := (Real.hasDerivAt_exp (-a*u)).comp u ((hasDerivAt_id' u).const_mul (-a))
  have f := (hasDerivAt_const u (1:ℝ)).add e
  have g := (Real.hasDerivAt_log (by positivity : 1+exp (-a*u) ≠ 0)).comp u f
  convert g using 1
  · funext x
    simp [Function.comp_apply,Pi.add_apply]
  · rw [show -a*u = -(a*u) by ring,← Real.sigmoid_mul_rexp_neg (a*u),Real.sigmoid_def]
    ring

def slope (α u : ℝ) :=
  if α = 1 then -u*density u else α*(sigmoid (α*u)-sigmoid u)/(1-α)

theorem profile_derivative {α : ℝ} (u : ℝ) :
    HasDerivAt (profile α) (slope α u) u := by
  by_cases h : α = 1
  · subst α
    have f : filled 1 = fun x => x * sigmoid (-x) := by
      funext x
      unfold filled BoseSum.heat
      simp only [one_mul]
      rw [← Real.sigmoid_mul_rexp_neg x,Real.sigmoid_def]
      ring
    rw [show profile 1 = fun x => soft 1 x + x*sigmoid (-x) from
      funext (fun x => by rw [RenyiMean.one, f]),slope,ite_eq_left rfl]
    have k := (Real.hasDerivAt_sigmoid (-u)).comp u (hasDerivAt_id' u).neg
    convert (soft_derivative 1 u).add ((hasDerivAt_id' u).mul k) using 1
    · funext x
      simp [Function.comp_apply,Pi.add_apply,Pi.mul_apply]
    · simp [Function.comp_apply,LogisticLaw.density,Real.sigmoid_neg]
      ring
  rw [show profile α = fun x => (soft α x - α*soft 1 x)/(1-α) from
    funext (RenyiMean.other h),slope,ite_eq_right h]
  convert ((soft_derivative α u).sub ((soft_derivative 1 u).const_mul α)).div_const
    (1-α) using 1
  simp only [neg_mul,one_mul,Real.sigmoid_neg]
  ring

theorem slope_derivative {α : ℝ} (h : α ≠ 1) (u : ℝ) :
    HasDerivAt (slope α) (α*(α*density (α*u)-density u)/(1-α)) u := by
  rw [show slope α = fun x => α*(sigmoid (α*x)-sigmoid x)/(1-α) by
    funext x; simp [slope,h]]
  have j := (Real.hasDerivAt_sigmoid (α*u)).comp u ((hasDerivAt_id' u).const_mul α)
  convert ((j.sub (Real.hasDerivAt_sigmoid u)).const_mul α).div_const (1-α) using 1
  all_goals simp only [density,Function.comp_apply,Pi.sub_apply,mul_one]
  ring

theorem density_finite (n : ℕ) : Integrable (fun u => density u * u^n) := by
  refine finite_moment zero_lt_one (by unfold density; fun_prop) (C := 1) ?_ n
  simpa using density_bound

theorem density_limit {l : Filter ℝ} (h : Tendsto abs l atTop) :
    Tendsto density l (𝓝 0) := by
  refine squeeze_zero_norm (fun x => ?_) (weight_limit zero_lt_one 0 h)
  simpa [tailWeight,Real.norm_eq_abs] using density_bound x

theorem density_slope_bound (u : ℝ) :
    |density u*(1-2*sigmoid u)| ≤ exp (-|u|) := by
  rw [abs_mul]
  have k : |1-2*sigmoid u| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith [sigmoid_nonneg u,sigmoid_le_one u]
  exact (mul_le_of_le_one_right (abs_nonneg _) k).trans (density_bound u)

theorem density_slope_finite (n : ℕ) :
    Integrable (fun u => density u*(1-2*sigmoid u)*u^n) := by
  refine finite_moment zero_lt_one (by unfold density; fun_prop) (C := 1) ?_ n
  simpa using density_slope_bound

theorem profile_bound {α : ℝ} (p : 0 < α) :
    ∃ b C : ℝ, 0 < b ∧ 0 ≤ C ∧ ∀ u, |profile α u| ≤ C*exp (-b*|u|) := by
  obtain ⟨δ,b,C,e⟩ := RenyiStrip.test p
  refine ⟨b,C,e.rate,e.bound,fun u => ?_⟩
  have h := e.decay (u:ℂ) (by simpa using e.width.le)
  simpa [RenyiMean.strip,Complex.norm_real,Real.norm_eq_abs] using h

theorem profile_limit {α : ℝ} (p : 0 < α) {l : Filter ℝ} (h : Tendsto abs l atTop) :
    Tendsto (profile α) l (𝓝 0) := by
  obtain ⟨b,C,j,_,f⟩ := profile_bound p
  have z := (weight_limit j 0 h).const_mul C
  rw [mul_zero] at z
  refine squeeze_zero_norm (fun x => ?_) z
  simpa [tailWeight,Real.norm_eq_abs] using f x

theorem sigmoid_diff_bound (α u : ℝ) :
    |sigmoid (α*u)-sigmoid u| ≤ exp (-α*|u|)+exp (-|u|) := by
  rcases le_total 0 u with h|h
  · rw [abs_of_nonneg h,show -α*u = -(α*u) by ring]
    have e : sigmoid (α*u)-sigmoid u =
        sigmoid (-u)-sigmoid (-(α*u)) := by rw [Real.sigmoid_neg,Real.sigmoid_neg]; ring
    rw [e]
    exact (abs_sub ..).trans (by rw [abs_of_nonneg (sigmoid_nonneg _),
      abs_of_nonneg (sigmoid_nonneg _)]; linarith [sigmoid_tail u, sigmoid_tail (α*u)])
  rw [abs_of_nonpos h,show -α * -u = α*u by ring,neg_neg]
  calc
    _ ≤ |sigmoid (α*u)| + |sigmoid u| := abs_sub ..
    _ ≤ _ := by
      rw [abs_of_nonneg (sigmoid_nonneg _),abs_of_nonneg (sigmoid_nonneg _)]
      simpa only [neg_neg] using add_le_add (sigmoid_tail (-(α*u))) (sigmoid_tail (-u))

theorem slope_bound_other {α : ℝ} (h : α ≠ 1) (u : ℝ) :
    |slope α u| ≤ (2*|α/(1-α)|)*exp (-(min α 1)*|u|) := by
  rw [slope,ite_eq_right h,show α*(sigmoid (α*u)-sigmoid u)/(1-α) =
    (α/(1-α))*(sigmoid (α*u)-sigmoid u) by ring,abs_mul]
  refine (mul_le_mul_of_nonneg_left (sigmoid_diff_bound α u) (abs_nonneg _)).trans ?_
  have a : exp (-α*|u|) ≤ exp (-(min α 1)*|u|) := by
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left α 1)) (abs_nonneg _))
  have b : exp (-|u|) ≤ exp (-(min α 1)*|u|) := by
    apply exp_le_exp.mpr
    calc
      -|u| = (-1:ℝ)*|u| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right α 1)) (abs_nonneg _)
  calc
    _ ≤ |α/(1-α)| * (2*exp (-(min α 1)*|u|)) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = _ := by ring

theorem slope_finite {α : ℝ} (p : 0 < α) (n : ℕ) :
    Integrable (fun u => slope α u * u^n) := by
  by_cases h : α = 1
  · subst α
    refine (density_finite (n+1)).neg.congr (ae_of_all _ fun u => ?_)
    change -(density u * u^(n+1)) = slope 1 u * u^n
    rw [slope,ite_eq_left rfl,pow_succ]
    ring
  have m : Continuous (slope α) := continuous_iff_continuousAt.mpr
    fun x => (slope_derivative h x).continuousAt
  exact finite_moment (lt_min p zero_lt_one) m.measurable (slope_bound_other h) n

theorem slope_limit {α : ℝ} (p : 0 < α) {l : Filter ℝ} (h : Tendsto abs l atTop) :
    Tendsto (slope α) l (𝓝 0) := by
  by_cases k : α = 1
  · subst α
    refine squeeze_zero_norm (fun x => ?_) (weight_limit zero_lt_one 1 h)
    rw [Real.norm_eq_abs,slope,ite_eq_left rfl,abs_mul,abs_neg,tailWeight,pow_one,neg_one_mul]
    exact mul_le_mul_of_nonneg_left (density_bound x) (abs_nonneg _)
  have z := (weight_limit (lt_min p zero_lt_one) 0 h).const_mul (2*|α/(1-α)|)
  rw [mul_zero] at z
  refine squeeze_zero_norm (fun x => ?_) z
  simpa [Real.norm_eq_abs,tailWeight] using slope_bound_other k x

theorem scaled_density_finite {α : ℝ} (p : 0 < α) :
    Integrable (fun u => density (α*u)) := by
  apply (integrable_comp_mul_left_iff density p.ne').mpr
  exact LogisticCoordinate.mass.1

theorem slope_second_finite {α : ℝ} (p : 0 < α) :
    Integrable (fun u => α*(α*density (α*u)-density u)/(1-α)) :=
  (((scaled_density_finite p).const_mul α).sub' LogisticCoordinate.mass.1).const_mul α
    |>.div_const (1-α)

end Continuum.ChordEntropy
