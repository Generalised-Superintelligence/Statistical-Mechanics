module

public import Dipolar.HalfLaplace
public import Mathlib.Analysis.PSeries

/-!
# One-sided Fourier factorization

The transform uses cycles per unit length. The constant c accounts
for the two factors of 2π in the exponent and the Gaussian moment.
-/

@[expose] public section
noncomputable section
open Real Set Filter Topology MeasureTheory Asymptotics
open scoped FourierTransform
open Dipolar.HalfLaplace
namespace Dipolar.Wave

def pulse (n x : ℝ) : ℝ := √x * exp (-(2*π*n) * x)

def wave (n x : ℝ) : ℂ := pulse n x

def scale : ℝ := π / (4 * (2*π)^3)

def coefficient (n y : ℝ) := (n^2 + y^2)^(-(3/2:ℝ))

theorem scale_pos : 0 < scale := by unfold scale; positivity

theorem pulse_nonneg (n x : ℝ) : 0 ≤ pulse n x := by unfold pulse; positivity

theorem pulse_zero (n : ℝ) {x : ℝ} (hx : x ≤ 0) : pulse n x = 0 := by
  rw [pulse,Real.sqrt_eq_zero_of_nonpos hx,zero_mul]

theorem continuous_pulse (n : ℝ) : Continuous (pulse n) := by unfold pulse; fun_prop

theorem continuous_wave (n : ℝ) : Continuous (wave n) := Complex.continuous_ofReal.comp (continuous_pulse n)

variable {n : ℝ}

theorem pulse_integrable (hn : 0 < n) : Integrable (pulse n) := by
  have eq : (Ioi 0).indicator (pulse n) = pulse n := by
    ext x
    by_cases hx : 0 < x
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem (show x ∉ Ioi (0:ℝ) from hx),pulse_zero n (le_of_not_gt hx)]
  rw [← eq,integrable_indicator_iff measurableSet_Ioi]
  unfold pulse
  simpa only [Real.sqrt_eq_rpow,Real.rpow_one] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1/2) (b := 2*π*n)
      (by norm_num) (show (0:ℝ)<1 by norm_num) (by positivity))

theorem wave_integrable (hn : 0 < n) : Integrable (wave n) := (pulse_integrable hn).ofReal

theorem wave_decay (hn : 0 < n) :
    (wave n) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ))) := by
  rw [cocompact_eq_atBot_atTop,isBigO_sup]
  constructor
  · refine isBigO_iff.mpr ⟨0,?_⟩
    filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
    simp [wave,pulse_zero n hx]
  · have t := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/2+2) (2*π*n) (by positivity)
    refine isBigO_iff.mpr ⟨1,?_⟩
    filter_upwards [t.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with x h hx
    rw [wave,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pulse_nonneg _ _),
      one_mul,Real.norm_eq_abs,abs_of_pos hx,abs_of_pos (Real.rpow_pos_of_pos hx _),
      Real.rpow_neg hx.le,← one_div,le_div_iff₀ (Real.rpow_pos_of_pos hx _),pulse,Real.sqrt_eq_rpow]
    rw [Real.rpow_add hx] at h
    exact (mul_right_comm ..).le.trans h.le

theorem fourier_laplace (n y : ℝ) :
    𝓕 (wave n) y = laplace (((2*π:ℝ):ℂ) * (n + (y:ℂ)*Complex.I)) := by
  rw [Real.fourier_real_eq_integral_exp_smul,laplace,
    setIntegral_eq_integral_of_forall_compl_eq_zero (by
      intro t ht
      rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt ht),Complex.ofReal_zero,zero_mul])]
  congr 1
  ext1 t
  simp only [smul_eq_mul,wave,pulse,Complex.ofReal_mul,Complex.ofReal_exp,
    Complex.ofReal_neg,Complex.ofReal_ofNat]
  rw [mul_left_comm,← Complex.exp_add]
  congr 2
  ring

theorem modulus (hn : 0 < n) (y : ℝ) :
    ‖𝓕 (wave n) y‖^2 = scale * coefficient n y := by
  have r : 0 < (((2*π:ℝ):ℂ) * (n + (y:ℂ)*Complex.I)).re := by
    simp
    positivity
  rw [fourier_laplace,laplace_squared r,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2*π),Complex.norm_add_mul_I,scale,coefficient,
    Real.rpow_neg (by positivity),Real.rpow_div_two_eq_sqrt _ (by positivity)]
  norm_num
  ring

theorem fourier_sum (hn : 0 < n) : Summable fun j : ℤ => 𝓕 (wave n) j := by
  have b := (Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<3/2)).mul_left (√scale)
  apply b.of_norm_bounded_eventually
  filter_upwards [eventually_cofinite_ne (0:ℤ)] with j hj
  have p : 0 < |(j:ℝ)| := abs_pos.mpr (by exact_mod_cast hj)
  apply le_of_sq_le_sq _ (by positivity)
  rw [modulus hn,mul_pow,Real.sq_sqrt scale_pos.le,← Real.rpow_mul_natCast p.le]
  apply mul_le_mul_of_nonneg_left _ scale_pos.le
  unfold coefficient
  rw [show (-(3/2:ℝ)) * ((2:ℕ):ℝ) = (2:ℝ) * (-(3/2:ℝ)) by norm_num,
    Real.rpow_mul p.le,Real.rpow_two,sq_abs]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by norm_num)

theorem poisson (hn : 0 < n) (x : ℝ) :
    ∑' j : ℤ, wave n (x+j) = ∑' j : ℤ, 𝓕 (wave n) j * fourier j (x : UnitAddCircle) :=
  Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable (continuous_wave _) (by norm_num)
    (wave_decay hn) (fourier_sum hn) x

end Dipolar.Wave
