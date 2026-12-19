module

public import Continuum.ChordDensityTails
public import Continuum.ReferenceValue
public import Continuum.LogisticWindow
public import Continuum.LogisticDensity
public import Continuum.ChordProfile
public import Continuum.TiltBound

/-!
# The centered resolvent of the correction density

The translated logistic density has finite moments, and its sine
transform follows from the even logistic Fourier window. The linear
part of the primitive cancels at field one before the final
integration.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Real
open Continuum.SpectrumCount (domain)
open Continuum.ShiftIntegral (coefficient)
open Continuum.TiltBound (tilt)
namespace Continuum.ChordDensity

theorem logistic_decay (u : ℝ) : LogisticLaw.density u ≤ exp (-|u|) := by
  unfold LogisticLaw.density
  rw [← sigmoid_neg]
  rcases le_total 0 u with h|h
  · rw [abs_of_nonneg h]
    exact (mul_le_of_le_one_left (sigmoid_nonneg _) (sigmoid_le_one u)).trans
      ((sigmoid_mul_rexp_neg u).symm.le.trans
        (mul_le_of_le_one_left (exp_pos _).le (sigmoid_le_one _)))
  rw [abs_of_nonpos h,neg_neg]
  have e := sigmoid_mul_rexp_neg (-u)
  rw [neg_neg] at e
  exact (mul_le_of_le_one_right (sigmoid_nonneg _) (sigmoid_le_one _)).trans
    (e.symm.le.trans (mul_le_of_le_one_left (exp_pos _).le (sigmoid_le_one _)))

theorem exponential_moment (n : ℕ) : Integrable (fun x : ℝ => |x|^n * exp (-|x|)) := by
  have n_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have p : IntegrableOn (fun x : ℝ => x^n * exp (-x)) (Ioi 0) := by
    simpa only [Real.rpow_natCast,Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := n) (by linarith only [n_nonneg]) (by norm_num))
  let f := fun x : ℝ => |x|^n * exp (-|x|)
  have right : IntegrableOn f (Ioi 0) := p.congr_fun
    (fun x hx => by simp only [f,abs_of_pos hx]) measurableSet_Ioi
  have left : IntegrableOn f (Iio 0) := by
    have j : IntegrableOn f (Ioi (-(0:ℝ))) := by simpa only [neg_zero] using right
    refine j.comp_neg_Iio.congr_fun (fun x _ => ?_) measurableSet_Iio
    simp only [f,abs_neg]
  have r : IntegrableOn f (Ici 0) := by
    rwa [integrableOn_Ici_iff_integrableOn_Ioi]
  have i := left.union r
  rw [Iio_union_Ici,integrableOn_univ] at i
  exact i

def shifted (v u : ℝ) := LogisticLaw.density (u+v)

theorem shifted_nonneg (v u : ℝ) : 0 ≤ shifted v u := LogisticLaw.positive _

theorem shifted_measurable (v : ℝ) : Measurable (shifted v) := by
  unfold shifted LogisticLaw.density
  fun_prop

theorem shifted_finite_moment (v : ℝ) (n : ℕ) :
    Integrable (fun u => shifted v u * u^n) := by
  refine ((exponential_moment n).const_mul (exp |v|)).mono'
    ((shifted_measurable v).mul (by fun_prop)).aestronglyMeasurable ?_
  apply ae_of_all
  intro u
  have s : shifted v u ≤ exp |v| * exp (-|u|) := by
    refine (logistic_decay _).trans ?_
    rw [← exp_add]
    apply exp_le_exp.mpr
    have a := abs_sub (u+v) v
    rw [add_sub_cancel_right] at a
    linarith
  rw [norm_mul,Real.norm_of_nonneg (shifted_nonneg v u),Real.norm_eq_abs,abs_pow]
  exact (mul_le_mul_of_nonneg_right s (pow_nonneg (abs_nonneg _) _)).trans_eq (by ring)

theorem shifted_finite (v : ℝ) : Integrable (shifted v) := by
  simpa only [pow_zero,mul_one] using shifted_finite_moment v 0

theorem shifted_sin_finite (v t : ℝ) :
    Integrable (fun u => shifted v u * sin (t*u)) := by
  refine (shifted_finite v).mono'
    ((shifted_measurable v).mul (by fun_prop)).aestronglyMeasurable ?_
  apply ae_of_all
  intro u
  simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (shifted_nonneg v u)]
  exact mul_le_of_le_one_right (shifted_nonneg v u) (abs_sin_le_one _)

theorem shifted_cos_finite (v t : ℝ) :
    Integrable (fun u => shifted v u * cos (t*u)) := by
  refine (shifted_finite v).mono'
    ((shifted_measurable v).mul (by fun_prop)).aestronglyMeasurable ?_
  apply ae_of_all
  intro u
  simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (shifted_nonneg v u)]
  exact mul_le_of_le_one_right (shifted_nonneg v u) (abs_cos_le_one _)

private theorem integral_window (f : ℝ → ℝ) :
    (∫ u, f u ∂LogisticLaw.law) = ∫ u, shifted 0 u * f u := by
  rw [LogisticDensity.representation,integral_withDensity_eq_integral_toReal_smul
    LogisticDensity.measurable_phi (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f]
  apply integral_congr_ae
  apply ae_of_all
  intro u
  simp [LogisticDensity.phi,ENNReal.toReal_ofReal (LogisticLaw.positive u),smul_eq_mul,shifted]

theorem shifted_sine (v t : ℝ) (ht : t ≠ 0) :
    (∫ u, shifted v u * sin (t*u)) = -(sin (t*v)) * (π*t/sinh (π*t)) := by
  have h := LogisticWindow.transform ht
  rw [integral_window,integral_window] at h
  have s : (∫ u, shifted v u * sin (t*u)) =
      ∫ u, shifted 0 u * sin (t*(u-v)) := by
    rw [← integral_add_right_eq_self (fun u => shifted 0 u * sin (t*(u-v))) v]
    congr 1
    ext u
    simp only [shifted, add_zero, add_sub_cancel_right]
  rw [s]
  have e (u : ℝ) : shifted 0 u * sin (t*(u-v)) =
      shifted 0 u * sin (t*u) * cos (t*v) - shifted 0 u * cos (t*u) * sin (t*v) := by
    rw [mul_sub,sin_sub]
    ring
  simp_rw [e]
  rw [integral_sub ((shifted_sin_finite 0 t).mul_const (cos (t*v)))
    ((shifted_cos_finite 0 t).mul_const (sin (t*v))),integral_mul_const,integral_mul_const,h.1,h.2]
  ring

private theorem shifted_first (v : ℝ) : (∫ u, shifted v u * u) = -v := by
  have a := ReferenceValue.centered v
  have e (u : ℝ) : -u * LogisticLaw.density (u+v) = -(shifted v u * u) := by unfold shifted;ring
  simp_rw [e,integral_neg] at a
  linarith

/-- At a single positive frequency the primitive's translated integral
has a linear term and a trigonometric term. They are kept together
until the field-one subtraction. -/
theorem inner_value {x : ℝ} (p : 0 < x) (v : ℝ) :
    (∫ u, shifted v u * primitive x u) =
      (-v + π * sin (v*(x/π))/sinh x)/sinh x := by
  have e (u : ℝ) : shifted v u * primitive x u =
      (shifted v u * u - (π/x) * (shifted v u * sin (x/π*u))) / sinh x := by
    unfold primitive
    ring
  have first : Integrable (fun u => shifted v u * u) := by
    simpa only [pow_one] using shifted_finite_moment v 1
  simp_rw [e,integral_div]
  rw [integral_sub first ((shifted_sin_finite v (x/π)).const_mul (π/x)),
    integral_const_mul,shifted_first,shifted_sine v (x/π) (div_ne_zero p.ne' pi_ne_zero)]
  congr 1
  rw [show π*(x/π)=x by field_simp, mul_comm (x/π) v]
  field_simp
  ring

theorem scaled_coefficient (v : ℝ) :
    (1+tilt v) • coefficient domain density (RealResolvent.test (tilt v)) =
      Complex.ofReal (∫ u, shifted v u * eta u) := by
  rw [transfer]
  simp_rw [ReferenceValue.rescale (TiltBound.domain v),TiltBound.recover,
    show ∀ x : ℝ, LogisticLaw.density (x+v) = shifted v x from fun _ => rfl]
  have h (x : ℝ) : shifted v x / (1+tilt v) * eta x =
      (shifted v x * eta x) / (1+tilt v) := by ring
  simp_rw [h,integral_div,Complex.real_smul,← Complex.ofReal_mul]
  congr 1
  have a : 0 < 1+tilt v := by linarith [TiltBound.domain v]
  field_simp

/-- Center subtraction is exactly the oscillatory correction in the
frequency calculation. Both inner integrals are absolutely integrable
in the remaining frequency by the cubic Fubini estimate. -/
theorem resolvent (v : ℝ) :
    (1+tilt v) • coefficient domain density (RealResolvent.test (tilt v)) -
      v • ((1+tilt 1) • coefficient domain density (RealResolvent.test (tilt 1))) =
      ↑(ChordProfile.correction v) := by
  obtain ⟨_,iv,ev⟩ := exchange (shifted v) (shifted_finite v) (shifted_finite_moment v 3)
  obtain ⟨_,io,eo⟩ := exchange (shifted 1) (shifted_finite 1) (shifted_finite_moment 1 3)
  rw [scaled_coefficient v,scaled_coefficient 1,Complex.real_smul,← Complex.ofReal_mul,
    ← Complex.ofReal_sub]
  congr 1
  rw [ev,eo,ChordProfile.correction]
  calc
    _ = 1/π^2 * ((∫ x in Ioi 0, ∫ u, shifted v u * primitive x u) -
        v*(∫ x in Ioi 0, ∫ u, shifted 1 u * primitive x u)) := by ring
    _ = 1/π^2 * ∫ x in Ioi (0:ℝ),
        ((∫ u, shifted v u * primitive x u) - v*(∫ u, shifted 1 u * primitive x u)) := by
      rw [integral_sub iv (io.const_mul v),integral_const_mul]
    _ = 1/π^2 * ∫ x in Ioi (0:ℝ),
        π*((sin (v*(x/π))-v*sin (x/π))/sinh x^2) := by
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x p
      rw [inner_value p v,inner_value p 1,one_mul]
      ring
    _ = _ := by rw [integral_const_mul];field_simp

end Continuum.ChordDensity
