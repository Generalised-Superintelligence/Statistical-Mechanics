module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Tactic

/-!
# A square root of the dipolar potential in Fourier space

The transform of the one-sided function √t exp(-2πnt) has squared
modulus proportional to (n²+y²)^(-3/2). We use the complex Gaussian
integral and integration by parts. No Bessel function is needed.
-/

@[expose] public section
noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped FourierTransform
namespace Dipolar.HalfLaplace

variable {b : ℂ}

theorem second_moment_integrable (hb : 0 < b.re) :
    Integrable fun x : ℝ => (x : ℂ)^2 * Complex.exp (-b * (x:ℂ)^2) := by
  refine ⟨by fun_prop,?_⟩
  rw [← hasFiniteIntegral_norm_iff]
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,norm_cexp_neg_mul_sq]
  simpa only [Real.rpow_two] using
    (integrable_rpow_mul_exp_neg_mul_sq hb (show -1 < (2:ℝ) by norm_num)).hasFiniteIntegral

theorem vanishing_flux (hb : 0 < b.re) :
    Tendsto (fun x : ℝ => (x:ℂ) * Complex.exp (-b * (x:ℂ)^2)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have u : Tendsto (fun x : ℝ => b.re*x^2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).const_mul_atTop hb
  have v : Tendsto (fun x : ℝ => (b.re*x^2 * exp (-(b.re*x^2))) / b.re) atTop (𝓝 0) := by
    simpa only [pow_one,zero_div,Function.comp_def] using
      ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp u).div_const b.re
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ v
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < x),
    norm_cexp_neg_mul_sq,neg_mul,mul_assoc,mul_div_cancel_left₀ _ hb.ne']
  exact mul_le_mul_of_nonneg_right (by nlinarith) (exp_pos _).le

theorem twice_second_moment (hb : 0 < b.re) :
    2 * (∫ x : ℝ in Ioi 0, (x : ℂ)^2 * Complex.exp (-b * (x:ℂ)^2)) =
      ((π:ℂ) / b) ^ (1/2:ℂ) / (2*b) := by
  have hv : b ≠ 0 := fun h => by rw [h] at hb; simp at hb
  let G : ℝ → ℂ := fun x => Complex.exp (-b * (x:ℂ)^2)
  have derivative (x : ℂ) : HasDerivAt (fun z => z * Complex.exp (-b*z^2))
      (Complex.exp (-b*x^2) - (2*b) * (x^2 * Complex.exp (-b*x^2))) x := by
    convert (hasDerivAt_id' x).mul (((hasDerivAt_pow 2 x).const_mul (-b)).cexp) using 1
    ring
  have g : IntegrableOn G (Ioi 0) := (integrable_cexp_neg_mul_sq hb).integrableOn
  have t : IntegrableOn (fun x : ℝ => (2*b) * ((x:ℂ)^2 * G x)) (Ioi 0) :=
    ((second_moment_integrable hb).const_mul _).integrableOn
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun x _ => (derivative x).comp_ofReal) (g.sub t) (vanishing_flux hb)
  change (∫ x : ℝ in Ioi 0, G x - (2*b) * ((x:ℂ)^2 * G x)) =
      0 - (0:ℂ) * G 0 at h
  rw [integral_sub g t,integral_const_mul,zero_mul,sub_zero] at h
  unfold G at h
  rw [integral_gaussian_complex_Ioi hb] at h
  rw [eq_div_iff (by exact mul_ne_zero two_ne_zero hv)]
  linear_combination -2 * h

def laplace (b : ℂ) :=
  ∫ t : ℝ in Ioi 0, (√t:ℂ) * Complex.exp (-b * (t:ℂ))

theorem laplace_eq (hb : 0 < b.re) :
    laplace b = ((π:ℂ) / b) ^ (1/2:ℂ) / (2*b) := by
  unfold laplace
  rw [← integral_comp_rpow_Ioi_of_pos (show (0:ℝ)<2 by norm_num),← twice_second_moment hb,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one,Real.rpow_two,Real.sqrt_sq (le_of_lt hx),
    Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_pow]
  ring

theorem laplace_squared (hb : 0 < b.re) :
    ‖laplace b‖^2 = π / (4 * ‖b‖^3) := by
  have h : (((π:ℂ)/b) ^ (1/2:ℂ)) ^ 2 = (π:ℂ)/b := by
    rw [← Complex.cpow_mul_nat]
    norm_num
  rw [laplace_eq hb,norm_div,div_pow,← norm_pow,h,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos,norm_mul,Complex.norm_ofNat]
  ring

end Dipolar.HalfLaplace
