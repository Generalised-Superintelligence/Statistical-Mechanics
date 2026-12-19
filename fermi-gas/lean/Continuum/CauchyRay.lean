module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Probability.Distributions.Cauchy

/-!
# Fourier transform of the standard Cauchy distribution

The Cauchy law supplies a finite comparison measure on each line.
The cusp of its characteristic function at zero has slope one.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology ProbabilityTheory Set
open scoped RealInnerProductSpace
open scoped FourierTransform
namespace Continuum.CauchyRay

abbrev law := cauchyMeasure 0 1
def laplace (x : ℝ) : ℂ := exp (-2*π*|x|)
def pdf (x : ℝ) := π⁻¹ * (1+x^2)⁻¹

theorem density (x : ℝ) : cauchyPDFReal 0 1 x = pdf x := by
  simp [pdf,cauchyPDFReal_def,add_comm]

theorem formula {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) :
    ∫ x, f x ∂law = ∫ x, pdf x • f x := by
  rw [law,cauchyMeasure_of_scale_ne_zero _ one_ne_zero,integral_withDensity_eq_integral_toReal_smul
    (measurable_cauchyPDF _ _) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _]
  have pos (x) : 0 ≤ pdf x := by unfold pdf; positivity
  simp only [cauchyPDF,density,ENNReal.toReal_ofReal (pos _)]

def left (w : ℝ) : ℂ := 2*π*(1-w*Complex.I)
def right (w : ℝ) : ℂ := -(2*π)*(1+w*Complex.I)
def integrand (w x : ℝ) := Complex.exp (↑(-2*π*x*w)*Complex.I) * laplace x

theorem upper (w : ℝ) : (right w).re < 0 := by simp [right]; positivity

theorem lower (w : ℝ) : 0 < (left w).re := by simp [left]; positivity

theorem on_left (w : ℝ) {x : ℝ} (h : x ∈ Iic (0:ℝ)) :
    Complex.exp (left w*x) = integrand w x := by
  rw [integrand,laplace,abs_of_nonpos h,Complex.ofReal_exp,← Complex.exp_add]
  unfold left
  push_cast
  congr 1
  ring

theorem on_right (w : ℝ) {x : ℝ} (h : x ∈ Ioi (0:ℝ)) :
    Complex.exp (right w*x) = integrand w x := by
  rw [integrand,laplace,abs_of_pos h,Complex.ofReal_exp,← Complex.exp_add]
  unfold right
  push_cast
  congr 1
  ring

theorem integrable (w : ℝ) : Integrable (integrand w) := by
  rw [← integrableOn_univ,← (Iic_union_Ioi : Iic (0:ℝ) ∪ Ioi 0 = univ)]
  exact ((integrableOn_exp_mul_complex_Iic (lower w) 0).congr_fun
    (fun _ => on_left w) measurableSet_Iic).union
    ((integrableOn_exp_mul_complex_Ioi (upper w) 0).congr_fun
      (fun _ => on_right w) measurableSet_Ioi)

theorem compute (w : ℝ) : (1:ℂ)/left w - 1/right w = pdf w := by
  have a : left w ≠ 0 := fun h => (lower w).ne' (by rw [h]; rfl)
  have b : right w ≠ 0 := fun h => (upper w).ne (by rw [h]; rfl)
  have c : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have d : (1:ℂ)+(w:ℂ)^2 ≠ 0 := by exact_mod_cast (by positivity : (1:ℝ)+w^2 ≠ 0)
  unfold pdf
  push_cast
  field_simp
  unfold left right
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem transform (w : ℝ) : 𝓕 laplace w = pdf w := by
  rw [fourier_real_eq_integral_exp_smul]
  change (∫ x, integrand w x) = _
  rw [← integral_add_compl measurableSet_Iic (integrable w) (s := Iic 0),compl_Iic,
    ← setIntegral_congr_fun measurableSet_Iic (fun _ => on_left w),
    ← setIntegral_congr_fun measurableSet_Ioi (fun _ => on_right w),
    integral_exp_mul_complex_Iic (lower w),integral_exp_mul_complex_Ioi (upper w)]
  simpa only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,neg_div,sub_eq_add_neg] using compute w

theorem invert (s : ℝ) :
    (∫ t, Complex.exp (↑(t*s)*Complex.I) ∂law) = (exp (-|s|):ℂ) := by
  have j : Integrable laplace := by
    rw [show laplace = integrand 0 by funext x; simp [integrand]]
    exact integrable 0
  have i : Integrable (𝓕 laplace) := by
    simpa only [show 𝓕 laplace = fun w => (pdf w:ℂ) from funext transform,
      show cauchyPDFReal 0 1 = pdf from funext density] using!
      (integrable_cauchyPDFReal 0 (γ := 1)).ofReal
  have a := j.fourierInv_fourier_eq i (v := s/(2*π)) (by unfold laplace; fun_prop)
  rw [fourierInv_eq_fourier_neg,fourier_real_eq_integral_exp_smul,laplace,abs_div,
    abs_of_pos (by positivity : (0:ℝ) < 2*π),show -2*π*(|s|/(2*π)) = -|s| by field_simp] at a
  rw [formula,← a]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    beta_reduce
    rw [transform,show -2*π*t* -(s/(2*π)) = t*s by field_simp,Complex.real_smul,smul_eq_mul,mul_comm]

theorem cosine (s : ℝ) : (∫ t, cos (t*s) ∂law) = exp (-|s|) := by
  have i : Integrable (fun t : ℝ => Complex.exp (↑(t*s)*Complex.I)) law :=
    (integrable_const (1:ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun t => (Complex.norm_exp_ofReal_mul_I (t*s)).le)
  simpa only [invert,Complex.ofReal_re,RCLike.re_to_complex,Complex.exp_ofReal_mul_I_re] using
    integral_re i

end Continuum.CauchyRay
