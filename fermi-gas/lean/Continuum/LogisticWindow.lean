module

public import Continuum.LogisticLaw
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Computing the thermal window

Uniform log odds converts the characteristic function to Euler's
beta integral. The reflection identity then supplies the hyperbolic
sine in the thermal kernel. At zero we keep the value one for the
characteristic function.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
open Continuum.ThresholdSpectrum Continuum.LogisticLaw
namespace Continuum.LogisticWindow

def phase (t u : ℝ) := Complex.exp ((↑(t*u) : ℂ) * Complex.I)

theorem integrable (t : ℝ) : Integrable (phase t) law := by
  refine (integrable_const (1:ℝ)).mono' (by unfold phase; fun_prop) ?_
  exact ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le

theorem beta (t : ℝ) : (∫ u, phase t u ∂law) =
    Complex.betaIntegral (1+t*Complex.I) (1-t*Complex.I) := by
  rw [law,integral_map measurable.aemeasurable (integrable t).aestronglyMeasurable,
    Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have a := hx.1
  have b := sub_pos.mpr hx.2
  beta_reduce
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr a.ne'),
    Complex.cpow_def_of_ne_zero (show 1-(x:ℂ) ≠ 0 by exact_mod_cast b.ne'),
    ← Complex.exp_add,phase,logit,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_log a.le,Complex.ofReal_log b.le,Complex.ofReal_sub,Complex.ofReal_one]
  congr 1
  ring

theorem reflection {t : ℝ} (p : t ≠ 0) :
    (∫ u, phase t u ∂law) = ↑(π*t/sinh (π*t)) := by
  have b : (t:ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr p) Complex.I_ne_zero
  rw [beta,Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simp) (by simp),
    show (1+(t:ℂ)*Complex.I)+(1-(t:ℂ)*Complex.I) = 1+1 by ring,
    Complex.Gamma_add_one 1 one_ne_zero,Complex.Gamma_one,mul_one,div_one,
    add_comm (1:ℂ),Complex.Gamma_add_one _ b,mul_assoc,Complex.Gamma_mul_Gamma_one_sub,
    ← mul_assoc (π:ℂ) (t:ℂ) Complex.I,Complex.sin_mul_I,Complex.ofReal_div,
    Complex.ofReal_sinh,Complex.ofReal_mul]
  have z : Complex.sinh ((π:ℂ)*t) ≠ 0 := by
    rw [← Complex.ofReal_mul,← Complex.ofReal_sinh,Complex.ofReal_ne_zero,
      Ne,Real.sinh_eq_zero]
    exact mul_ne_zero pi_ne_zero p
  have := Complex.I_ne_zero
  field_simp

theorem transform {t : ℝ} (p : t ≠ 0) :
    (∫ u, cos (t*u) ∂law) = π*t/sinh (π*t) ∧ (∫ u, sin (t*u) ∂law) = 0 := by
  have r : (∫ u, (phase t u).re ∂law) = (∫ u, phase t u ∂law).re := integral_re (integrable t)
  have i : (∫ u, (phase t u).im ∂law) = (∫ u, phase t u ∂law).im := integral_im (integrable t)
  rw [reflection p,Complex.ofReal_re] at r
  rw [reflection p,Complex.ofReal_im] at i
  simp only [phase,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im] at r i
  exact ⟨r,i⟩

theorem multiplier {t : ℝ} (p : t ≠ 0) :
    window law t = SinhWindow.weight (π*t) := by
  rw [square,(transform p).1,(transform p).2,SinhWindow.weight]
  ring

theorem decay : ThresholdRays.Decay law := by
  refine ⟨2/π,by positivity,fun t => ?_⟩
  by_cases p : t = 0
  · rw [p,abs_zero,mul_zero]
    positivity
  have b := SinhWindow.decay (π*t)
  rw [abs_mul,abs_of_pos pi_pos,mul_left_comm] at b
  rw [multiplier p]
  exact (le_div_iff₀' pi_pos).mpr b

end Continuum.LogisticWindow
