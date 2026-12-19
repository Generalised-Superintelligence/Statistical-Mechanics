module

public import Continuum.LogisticCoordinate
public import Continuum.ChordPhase
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The primitive of the continuous correction

Subtracting the first Taylor term before integrating the hyperbolic
sine kernel gives a cubic bound. This controls the joint absolute
integral and permits changing the order for every test with a finite
absolute cubic moment.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Real
open Continuum.SpectrumCount (domain)
open Continuum.ShiftIntegral (coefficient)
namespace Continuum.ChordDensity

def primitive (x u : ℝ) :=
  (u - π/x * sin (x/π * u)) / sinh x

def eta (u : ℝ) :=
  (1/π^2) * ∫ x in Ioi (0:ℝ), primitive x u

abbrev η := eta

def density (t : ℝ) : ℂ := ↑(eta (LogisticLaw.logit t))

def kernel (x : ℝ) := x^2 / sinh x

def cubicConstant := (1/π^2) * ∫ x in Ioi (0:ℝ), kernel x

theorem primitive_measurable : Measurable (Function.uncurry primitive) := by
  unfold Function.uncurry primitive
  fun_prop

theorem kernel_measurable : Measurable kernel := by unfold kernel; fun_prop

theorem kernel_nonneg {x : ℝ} (h : 0 < x) : 0 ≤ kernel x :=
  div_nonneg (sq_nonneg _) (Real.sinh_nonneg_iff.mpr h.le)

theorem kernel_finite : IntegrableOn kernel (Ioi 0) := by
  have tail : IntegrableOn (fun x : ℝ => x^2 * exp (-x)) (Ioi 0) := by
    simpa only [Real.rpow_two,Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := 2) (by norm_num) (by norm_num))
  have short : IntegrableOn kernel (Ioc 0 1) := by
    refine (integrableOn_const (C := (1:ℝ)) measure_Ioc_lt_top.ne).mono'
      kernel_measurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x h
    have lower := (Real.sinh_le_self_iff (x := -x)).mpr (by linarith [h.1])
    rw [Real.sinh_neg] at lower
    have lower' : x ≤ sinh x := by linarith
    rw [Real.norm_of_nonneg (kernel_nonneg h.1),kernel,div_le_iff₀ (Real.sinh_pos_iff.mpr h.1),one_mul]
    nlinarith only [mul_nonneg h.1.le (sub_nonneg.mpr h.2),lower']
  have long : IntegrableOn kernel (Ioi 1) := by
    have large : IntegrableOn (fun x => 4 * (x^2 * exp (-x))) (Ioi 0) := tail.const_mul 4
    refine (large.mono_set (Ioi_subset_Ioi (by norm_num))).mono'
      kernel_measurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 1 < x := hx
    have h : 0 < x := by linarith
    have a := Real.add_one_le_exp (x+x)
    rw [Real.exp_add] at a
    have b : 2/exp x ≤ exp x := (div_le_iff₀ (exp_pos x)).mpr (by linarith)
    rw [div_eq_mul_inv] at b
    have c : exp x / 4 ≤ sinh x := by
      rw [Real.sinh_eq,Real.exp_neg]
      linarith
    have s : 0 < sinh x := Real.sinh_pos_iff.mpr h
    rw [Real.norm_of_nonneg (kernel_nonneg h),kernel]
    calc
      x^2/sinh x ≤ x^2/(exp x/4) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) c
      _ = 4 * (x^2 * exp (-x)) := by rw [exp_neg];field_simp
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 1)]
  exact short.union long

theorem primitive_bound {x : ℝ} (h : 0 < x) (u : ℝ) :
    |primitive x u| ≤ kernel x * |u|^3 := by
  have p : 0 < π/x := div_pos pi_pos h
  have j : 0 < sinh x := Real.sinh_pos_iff.mpr h
  have e : u - π/x * sin (x/π * u) =
      π/x * (x/π * u - sin (x/π * u)) := by field_simp
  rw [primitive,e,abs_div,abs_mul,abs_of_pos p,abs_of_pos j]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.abs_sub_sin_le (x/π * u)) p.le) j.le).trans ?_
  rw [abs_mul,abs_of_pos (div_pos h pi_pos),mul_pow]
  have v : π/x * ((x/π)^3 * |u|^3 / 6) / sinh x =
      (kernel x * |u|^3) / (6*π^2) := by unfold kernel;field_simp
  rw [v]
  exact div_le_self (mul_nonneg (kernel_nonneg h) (pow_nonneg (abs_nonneg u) _))
    (by nlinarith [Real.pi_gt_three,sq_nonneg (π-3)])

theorem primitive_finite (u : ℝ) : IntegrableOn (fun x => primitive x u) (Ioi 0) := by
  refine (kernel_finite.mul_const (|u|^3)).mono' ?_ ?_
  · have h : Measurable (fun x => primitive x u) := by unfold primitive;fun_prop
    exact h.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x h
  rw [Real.norm_eq_abs]
  exact primitive_bound h u

theorem eta_measurable : Measurable eta := by
  have m : Measurable (Function.uncurry (fun u x => primitive x u)) := by
    unfold Function.uncurry primitive
    fun_prop
  exact measurable_const.mul m.stronglyMeasurable.integral_prod_right'.measurable

theorem density_measurable : Measurable density :=
  Complex.continuous_ofReal.measurable.comp (eta_measurable.comp LogisticLaw.measurable)

theorem cubicConstant_nonneg : 0 ≤ cubicConstant := by
  unfold cubicConstant
  exact mul_nonneg (by positivity) (integral_nonneg_of_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ h => kernel_nonneg h))

theorem eta_bound (u : ℝ) : |eta u| ≤ cubicConstant * |u|^3 := by
  have h := norm_integral_le_of_norm_le (kernel_finite.mul_const (|u|^3))
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => by
      rw [Real.norm_eq_abs]
      exact primitive_bound hx u)
  rw [Real.norm_eq_abs,integral_mul_const] at h
  rw [eta,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/π^2),cubicConstant,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem primitive_odd (x u : ℝ) : primitive x (-u) = -primitive x u := by
  rw [primitive,mul_neg,sin_neg]
  unfold primitive
  ring

theorem eta_odd (u : ℝ) : eta (-u) = -eta u := by
  simp_rw [eta,primitive_odd,integral_neg,mul_neg]

theorem reflect (t : ℝ) : density (1-t) = -density t := by
  have h : LogisticLaw.logit (1-t) = -LogisticLaw.logit t := by
    unfold LogisticLaw.logit
    rw [show 1-(1-t)=t by ring]
    ring
  rw [density,h,eta_odd,Complex.ofReal_neg,density]

private theorem product_finite (f : ℝ → ℝ) (hf : Integrable f)
    (hm : Integrable (fun u => f u * u ^ 3)) :
    Integrable (Function.uncurry (fun (x u : ℝ) => f u * primitive x u))
      ((volume.restrict (Ioi (0:ℝ))).prod volume) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have d := kernel_finite.mul_prod hm.norm
  have meas : AEStronglyMeasurable
      (Function.uncurry (fun (x u : ℝ) => f u * primitive x u)) (μ.prod volume) :=
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      primitive_measurable.aestronglyMeasurable
  refine d.mono' meas ?_
  have s : ∀ᵐ v : ℝ × ℝ ∂μ.prod volume, v.1 ∈ Ioi (0:ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [s] with v h
  rcases v with ⟨x,u⟩
  simp only [Function.uncurry_apply_pair,norm_mul,Real.norm_eq_abs,abs_pow]
  calc
    _ ≤ |f u| * (kernel x * |u|^3) :=
      mul_le_mul_of_nonneg_left (primitive_bound h u) (abs_nonneg _)
    _ = _ := by ring

theorem exchange (f : ℝ → ℝ) (hf : Integrable f)
    (hm : Integrable (fun u => f u * u ^ 3)) :
    Integrable (fun u => f u * eta u) ∧
      IntegrableOn (fun x => ∫ u, f u * primitive x u) (Ioi 0) ∧
      (∫ u, f u * eta u) = (1/π^2) * ∫ x in Ioi (0:ℝ), ∫ u, f u * primitive x u := by
  have joint := product_finite f hf hm
  have a := joint.integral_prod_right
  have b := joint.integral_prod_left
  have eq := integral_integral_swap joint
  simp only [Function.uncurry_apply_pair,integral_const_mul] at a b eq
  refine ⟨?_,b,?_⟩
  · refine (a.const_mul (1/π^2)).congr (ae_of_all _ fun u => ?_)
    simp only [eta];ring
  simp only [eta]
  calc
    (∫ u, f u * (1/π^2 * ∫ x in Ioi 0, primitive x u)) =
        (∫ u, 1/π^2 * (f u * ∫ x in Ioi 0, primitive x u)) :=
      integral_congr_ae (ae_of_all _ fun _ => by ring)
    _ = _ := by rw [integral_const_mul,← eq]

/-- The logistic substitution transfers the derivative functional to a
real integral without any a priori restriction on the test. -/
theorem transfer (f : ℝ → ℝ) :
    coefficient domain density f =
      Complex.ofReal (∫ u, (deriv f (sigmoid u)*LogisticLaw.density u) * eta u) := by
  simp only [coefficient,density,← Complex.ofReal_mul,integral_complex_ofReal]
  rw [LogisticCoordinate.integral]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h : LogisticLaw.logit (sigmoid x) = x :=
    Real.sigmoid_injective (LogisticLaw.inverse (RenyiMean.interior x))
  dsimp only
  rw [h]
  ring

end Continuum.ChordDensity
