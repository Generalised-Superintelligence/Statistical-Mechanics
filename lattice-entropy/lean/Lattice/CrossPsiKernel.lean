module

public import Continuum.ThermalKernel
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The positive, integrable difference between the cold and thermal
one-dimensional kernels. -/

@[expose] public section
noncomputable section

open Real MeasureTheory Set Filter Topology
open scoped Classical
open Continuum.SinhWindow
namespace Lattice.CrossPsi

def gap (a t : ℝ) := 1/t^2-kernel a t

theorem gap_nonneg (a t : ℝ) : 0 ≤ gap a t := by
  have e : kernel a t = weight (a*t)/t^2 := by
    have h := Continuum.SinhWindow.identity a t
    have he : weight (a*t)/(π*t^2) = π⁻¹*(weight (a*t)/t^2) := by
      rw [div_eq_mul_inv,mul_inv,div_eq_mul_inv]; ring
    rw [he] at h
    exact (mul_left_cancel₀ (inv_ne_zero pi_ne_zero) h).symm
  unfold gap
  rw [e]
  exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Continuum.SinhWindow.range (a*t)).2 (sq_nonneg _))

theorem gap_even (a t : ℝ) : gap a (-t) = gap a t := by
  simp [gap,kernel,div_neg]

theorem gap_zero (a : ℝ) : gap a 0 = 0 := by simp [gap,kernel]

theorem gap_measurable (a : ℝ) : Measurable (gap a) := by
  unfold gap kernel
  fun_prop

def primitive (t : ℝ) := cosh t / sinh t - 1/t

theorem sinh_le_t_cosh {t : ℝ} (ht : 0 ≤ t) : sinh t ≤ t * cosh t := by
  let f (x : ℝ) := x*cosh x-sinh x
  have hd (x : ℝ) : HasDerivAt f (x*sinh x) x := by
    have h := ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
    change HasDerivAt f (1*cosh x+x*sinh x-cosh x) x at h
    convert h using 1
    ring
  have hm : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(hd x).deriv]
      have h : 0 < x := by simpa using hx
      exact mul_nonneg h.le (Real.sinh_nonneg_iff.mpr h.le))
  have h := hm (show (0:ℝ) ∈ Ici 0 by simp) ht ht
  dsimp [f] at h
  simpa using h

theorem t_exp_neg_le_sinh {t : ℝ} (_ht : 0 ≤ t) : t*exp (-t) ≤ sinh t := by
  have he := add_one_le_exp (2*t)
  rw [show 2*t = t+t by ring,exp_add] at he
  have h := mul_le_mul_of_nonneg_right he (exp_pos (-t)).le
  have eq : exp t*exp t*exp (-t) = exp t := by
    rw [exp_neg]
    field_simp
  rw [eq] at h
  rw [Real.sinh_eq]
  nlinarith

theorem primitive_range {t : ℝ} (ht : 0 < t) : primitive t ∈ Icc (0:ℝ) 1 := by
  have hs := Real.sinh_pos_iff.mpr ht
  constructor
  · unfold primitive
    apply sub_nonneg.mpr
    apply (div_le_div_iff₀ ht hs).mpr
    simpa [mul_comm] using sinh_le_t_cosh ht.le
  · have h : (cosh t-sinh t)/sinh t ≤ 1/t := by
      apply (div_le_div_iff₀ hs ht).mpr
      rw [cosh_sub_sinh,mul_comm (exp (-t)) t,one_mul]
      exact t_exp_neg_le_sinh ht.le
    have eq : (cosh t-sinh t)/sinh t = cosh t/sinh t-1 := by
      rw [sub_div,div_self hs.ne']
    rw [eq] at h
    unfold primitive
    linarith

theorem primitive_derivative {t : ℝ} (ht : 0 < t) : HasDerivAt primitive (gap 1 t) t := by
  have hs := (Real.sinh_pos_iff.mpr ht).ne'
  have h := ((Real.hasDerivAt_cosh t).div (Real.hasDerivAt_sinh t) hs).sub
    ((hasDerivAt_const t (1:ℝ)).div (hasDerivAt_id t) ht.ne')
  change HasDerivAt primitive _ t at h
  convert h using 1
  unfold gap kernel
  simp only [one_mul,id_eq,zero_mul,one_div,mul_one,inv_pow,zero_sub]
  have e : sinh t*sinh t-cosh t*cosh t = -1 := by nlinarith [cosh_sq_sub_sinh_sq t]
  rw [e]
  ring

theorem gap_continuousOn : ContinuousOn (gap 1) (Ioi 0) := by
  intro t ht
  have h : 0 < t := ht
  have hs := (Real.sinh_pos_iff.mpr h).ne'
  unfold gap kernel
  exact ((continuousAt_const.div ((continuousAt_id.pow 2)) (pow_ne_zero _ h.ne')).sub
    ((continuousAt_const.div (Real.continuous_sinh.continuousAt.comp
      (continuousAt_const.mul continuousAt_id)) (by simpa using hs)).pow 2)).continuousWithinAt

theorem interval_bound {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u) :
    IntegrableOn (gap 1) (Ioc l u) ∧ (∫ t in Ioc l u, gap 1 t) ≤ 1 := by
  have hcont : ContinuousOn (gap 1) (Icc l u) :=
    gap_continuousOn.mono (fun _ ht => hl.trans_le ht.1)
  have hint := (hcont.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  have he : (∫ t in Ioc l u, gap 1 t) = primitive u-primitive l := by
    rw [← intervalIntegral.integral_of_le hlu]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => primitive_derivative (by rw [uIcc_of_le hlu] at hx; exact hl.trans_le hx.1))
      ((by simpa only [uIcc_of_le hlu] using hcont) : ContinuousOn (gap 1) (uIcc l u)).intervalIntegrable
  refine ⟨hint,?_⟩
  rw [he]
  linarith [(primitive_range hl).1,(primitive_range (hl.trans_le hlu)).2]

private theorem gap_positive_ray :
    IntegrableOn (gap 1) (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), gap 1 t) ≤ 1 := by
  let a (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
  let b (n : ℕ) : ℝ := (n:ℝ)+1
  let C (n : ℕ) := Ioc (a n) (b n)
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have ha (n : ℕ) : 0 < a n := by unfold a; positivity
  have hab (n : ℕ) : a n ≤ b n := by
    have h : 1 ≤ b n := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      _ ≤ 1 := (inv_le_one₀ (by positivity : (0:ℝ) < (n:ℝ)+1)).mpr h
      _ ≤ _ := h
  have hC (n : ℕ) : C n ⊆ Ioi 0 := fun x hx => (ha n).trans hx.1
  have hμ (n : ℕ) : μ.restrict (C n) = (volume : Measure ℝ).restrict (C n) :=
    Measure.restrict_restrict_of_subset (hC n)
  have hb : Tendsto b atTop atTop := by
    exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have haz : Tendsto a atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hb
  have cover : AECover μ atTop C := by
    constructor
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
      filter_upwards [haz.eventually_lt_const hx,hb (Ici_mem_atTop x)] with n hn hl
      exact ⟨hn,hl⟩
    · exact fun _ => measurableSet_Ioc
  have bounds (n : ℕ) : IntegrableOn (gap 1) (C n) μ ∧ (∫ t in C n, gap 1 t ∂μ) ≤ 1 := by
    unfold IntegrableOn
    rw [hμ n]
    exact interval_bound (ha n) (hab n)
  have hi := cover.integrable_of_integral_bounded_of_nonneg_ae 1
    (fun n => (bounds n).1) (ae_of_all _ (gap_nonneg 1))
    (Eventually.of_forall fun n => (bounds n).2)
  have hb := le_of_tendsto (cover.integral_tendsto_of_countably_generated hi)
    (Eventually.of_forall fun n => (bounds n).2)
  exact ⟨hi,hb⟩

theorem gap_one_integral : Integrable (gap 1) ∧ (∫ t, gap 1 t) ≤ 2 := by
  let g := (Ioi (0:ℝ)).indicator (gap 1)
  have hpos : Integrable g := (integrable_indicator_iff measurableSet_Ioi).mpr gap_positive_ray.1
  have hneg : Integrable (fun t : ℝ => g (-t)) := hpos.comp_neg
  have he : gap 1 = (fun t => g t+g (-t)) := by
    funext t
    rcases lt_trichotomy t 0 with h | h | h
    · simp [g,show t ∉ Ioi (0:ℝ) by simpa using h.le,show -t ∈ Ioi (0:ℝ) by simpa using h,gap_even]
    · simp [g,h,gap_zero]
    · simp [g,show t ∈ Ioi (0:ℝ) by exact h,show -t ∉ Ioi (0:ℝ) by simpa using h.le]
  rw [he]
  refine ⟨hpos.add hneg,?_⟩
  rw [integral_add hpos hneg]
  have hn : (∫ t : ℝ, g (-t)) = ∫ t : ℝ, g t := by
    simpa using Measure.integral_comp_mul_left g (-1)
  rw [hn,show (∫ t : ℝ, g t) = ∫ t in Ioi (0:ℝ), gap 1 t from
    integral_indicator measurableSet_Ioi]
  linarith [gap_positive_ray.2]

theorem gap_scale {a : ℝ} (ha : 0 < a) (t : ℝ) : gap a t = a^2 * gap 1 (a*t) := by
  unfold gap kernel
  rw [one_mul,mul_sub,mul_pow]
  by_cases ht : t = 0
  · simp [ht]
  · have hs : sinh (a*t) ≠ 0 := Real.sinh_ne_zero.mpr (mul_ne_zero ha.ne' ht)
    field_simp [ha.ne',ht,hs]

theorem gap_integral {a : ℝ} (ha : 0 < a) :
    Integrable (gap a) ∧ (∫ t, gap a t) ≤ 2*a := by
  have hi := (integrable_comp_mul_left_iff (gap 1) ha.ne').mpr gap_one_integral.1
  have he : gap a = fun t => a^2*gap 1 (a*t) := funext (gap_scale ha)
  rw [he]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr ha),
    smul_eq_mul,← mul_assoc,show a^2*a⁻¹ = a by field_simp]
  linarith [mul_le_mul_of_nonneg_left gap_one_integral.2 ha.le]

#print axioms gap_integral
end Lattice.CrossPsi
