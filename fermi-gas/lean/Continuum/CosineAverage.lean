module

public import Continuum.AbsoluteCosine
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A cosine difference averages a Hölder continuous profile

The signed cosine difference has total mass π/2 on the positive ray.
Its absolute half-moment is finite. This yields a uniform square-root
rate for replacing a rescaled profile by its value at the origin.
-/

@[expose] public section
noncomputable section

open Real MeasureTheory Set

namespace Continuum.CosineAverage

def kernel (t : ℝ) : ℝ := (Real.cos t - Real.cos (2 * t)) / t ^ 2

private theorem kernel_test (t : ℝ) :
    kernel t = Real.pi * (AbsoluteCosine.test 2 0 t - AbsoluteCosine.test 1 0 t) := by
  simp only [kernel, AbsoluteCosine.test, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    zero_add, mul_one, mul_comm 2 t]
  by_cases h : t = 0
  · simp [h]
  field_simp [h, Real.pi_ne_zero]
  ring

theorem integrable_kernel : Integrable kernel := by
  have hh := ((AbsoluteCosine.integrable 2 0).sub (AbsoluteCosine.integrable 1 0)).const_mul Real.pi
  apply hh.congr
  exact ae_of_all _ fun t => (kernel_test t).symm

theorem integral_kernel_full : (∫ t, kernel t) = Real.pi := by
  simp_rw [kernel_test]
  rw [integral_const_mul, integral_sub (AbsoluteCosine.integrable 2 0)
    (AbsoluteCosine.integrable 1 0), AbsoluteCosine.formula, AbsoluteCosine.formula]
  norm_num

theorem integral_kernel : (∫ t in Ioi (0 : ℝ), kernel t) = Real.pi / 2 := by
  have h := integral_comp_neg_Ioi (0 : ℝ) kernel
  have ev : ∀ t : ℝ, kernel (-t) = kernel t := by
    intro t
    simp [kernel, mul_neg]
  simp_rw [ev, neg_zero] at h
  have hh := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) integrable_kernel
  rw [compl_Ioi, ← h, integral_kernel_full] at hh
  linarith

private theorem kernel_near {t : ℝ} (ht : 0 < t) : |kernel t| ≤ 3 := by
  have h₁ : 1 - Real.cos t ≤ t ^ 2 / 2 := by
    linarith only [one_sub_sq_div_two_le_cos (x := t)]
  have h₂ : 1 - Real.cos (2*t) ≤ (2*t) ^ 2 / 2 := by
    linarith only [one_sub_sq_div_two_le_cos (x := 2*t)]
  rw [kernel, abs_div, abs_of_nonneg (sq_nonneg t), div_le_iff₀ (sq_pos_of_pos ht), abs_le]
  constructor
  · linarith only [h₁, Real.cos_le_one (2*t), sq_nonneg t]
  · nlinarith only [h₂, Real.cos_le_one t, sq_nonneg t]

private theorem kernel_far {t : ℝ} (ht : 0 < t) : |kernel t| ≤ 2 / t ^ 2 := by
  rw [kernel, abs_div, abs_of_nonneg (sq_nonneg t),
    div_le_div_iff_of_pos_right (sq_pos_of_pos ht)]
  exact (abs_sub_le (Real.cos t) 0 (Real.cos (2*t))).trans (by
    simp only [sub_zero, zero_sub, abs_neg]
    linarith only [Real.abs_cos_le_one t, Real.abs_cos_le_one (2*t)])

private theorem moment_measurable : Measurable (fun t => |kernel t| * Real.sqrt t) := by
  unfold kernel
  fun_prop

/-- The absolute half-moment of the cosine difference is finite. -/
theorem integrable_half_moment :
    IntegrableOn (fun t => |kernel t| * Real.sqrt t) (Ioi 0) := by
  have hsmall : IntegrableOn (fun t => |kernel t| * Real.sqrt t) (Ioc 0 1) := by
    refine (integrableOn_const (C := (3 : ℝ)) (by simp [Real.volume_Ioc])).mono'
      moment_measurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume) (s := Ioc (0 : ℝ) 1)]
      with t ht
    change ‖|kernel t| * Real.sqrt t‖ ≤ 3
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))]
    calc
      _ ≤ 3 * Real.sqrt t := mul_le_mul_of_nonneg_right (kernel_near ht.1) (Real.sqrt_nonneg _)
      _ ≤ 3 := by
        simpa using mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr ht.2) (by norm_num : (0:ℝ) ≤ 3)
  have hlarge : IntegrableOn (fun t => |kernel t| * Real.sqrt t) (Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (a := -(3/2 : ℝ)) (by norm_num) zero_lt_one).const_mul 2).mono'
      moment_measurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (1 : ℝ))]
      with t ht
    have ht₀ := zero_lt_one.trans ht
    change ‖|kernel t| * Real.sqrt t‖ ≤ 2 * t ^ (-(3/2):ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))]
    calc
      _ ≤ (2 / t ^ 2) * Real.sqrt t := mul_le_mul_of_nonneg_right (kernel_far ht₀) (Real.sqrt_nonneg _)
      _ = 2 * t ^ (-(3/2):ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_two t, div_eq_mul_inv, mul_assoc,
          ← Real.rpow_neg ht₀.le, ← Real.rpow_add ht₀]
        norm_num
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hsmall.union hlarge

/-- A uniform quantitative averaging bound for every measurable profile
with the stated square-root modulus at zero. -/
theorem uniform_average_error :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : ℝ → ℝ) (C R : ℝ), Measurable f →
      0 ≤ C → 0 < R →
      (∀ d : ℝ, 0 < d → |f d - f 0| ≤ C * Real.sqrt d) →
      |(∫ t in Ioi 0, kernel t * f (t/R)) - Real.pi/2 * f 0| ≤ A*C / Real.sqrt R := by
  let A := ∫ t in Ioi (0 : ℝ), |kernel t| * Real.sqrt t
  refine ⟨A, integral_nonneg (fun _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)), ?_⟩
  intro f C R hm hC hR hmod
  let M := C / Real.sqrt R
  let e : ℝ → ℝ := fun t => kernel t * (f (t/R) - f 0)
  have hM : 0 ≤ M := div_nonneg hC (Real.sqrt_nonneg _)
  have hb : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ‖e t‖ ≤ M * (|kernel t| * Real.sqrt t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0 : ℝ))]
      with t ht
    change 0 < t at ht
    have h := hmod (t/R) (div_pos ht hR)
    rw [Real.sqrt_div ht.le] at h
    change ‖kernel t * (f (t/R) - f 0)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by
      dsimp [M]
      ring)
  have hi : IntegrableOn (fun t => M * (|kernel t| * Real.sqrt t)) (Ioi 0) :=
    integrable_half_moment.const_mul M
  have he : IntegrableOn e (Ioi 0) := hi.mono' (by
    apply Measurable.aestronglyMeasurable
    dsimp [e, kernel]
    fun_prop) hb
  have hk : IntegrableOn (fun t => kernel t * f 0) (Ioi 0) :=
    integrable_kernel.integrableOn.mul_const _
  have hf : (fun t => kernel t * f (t/R)) =
      fun t => e t + kernel t * f 0 := by
    ext t
    dsimp [e]
    ring
  rw [hf, integral_add he hk, integral_mul_const,
    integral_kernel, add_sub_cancel_right, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), M * (|kernel t| * Real.sqrt t) :=
      MeasureTheory.norm_integral_le_of_norm_le hi hb
    _ = A * C / Real.sqrt R := by
      rw [integral_const_mul]
      dsimp [A, M]
      ring

#print axioms integral_kernel
#print axioms integrable_half_moment
#print axioms uniform_average_error

end Continuum.CosineAverage
