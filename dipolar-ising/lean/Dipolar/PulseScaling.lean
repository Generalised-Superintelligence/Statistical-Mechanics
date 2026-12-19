module

public import Dipolar.HalfModes

/-!
# Scaling at the square-root edge of the staggered kernel
-/

@[expose] public section
noncomputable section
open Real Set Filter Topology MeasureTheory
open Dipolar.Wave Dipolar.Periodization Dipolar.PhysicalMix
open scoped FourierTransform
open Dipolar.HalfModes
namespace Dipolar.PulseScaling

def factor (x : ℝ) := x * √x * exp (π*x)
def profile (n : ℕ) (x : ℝ) := √(x/n + 1/2) * pulse 2 x

theorem mass : (∫ x : ℝ, pulse 2 x) = 1/(16*π) := by
  have e : 𝓕 (wave 2) 0 = ↑(∫ x, pulse 2 x) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp [wave,integral_complex_ofReal]
  have k : coefficient 2 0 = 1/8 := by
    unfold coefficient
    rw [zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have h := Wave.modulus (by norm_num : (0:ℝ) < 2) 0
  rw [e,Complex.norm_real,Real.norm_eq_abs,sq_abs,k,scale] at h
  have t : (∫ x, pulse 2 x)^2 = (1/(16*π))^2 := by
    rw [h]
    field_simp
    ring
  exact (sq_eq_sq₀ (integral_nonneg fun x => pulse_nonneg _ _) (by positivity)).mp t

theorem rescale {n : ℕ} (p : 0 < n) (x : ℝ) :
    profile n x = (√n * exp (π*n)) * left n (x/n) := by
  have h : 0 < (n:ℝ) := by positivity
  unfold profile left pulse
  rw [Real.sqrt_div' x h.le]
  have e : exp (π*n) * (exp (-(2*π*n)*(x/n+1/2)) * exp (-(2*π*n)*(x/n))) =
      exp (-(2*π*2)*x) := by
    rw [← exp_add,← exp_add]
    congr 1
    field_simp
    ring
  rw [← e]
  field_simp

theorem integral {n : ℕ} (p : 0 < n) :
    (∫ x, profile n x) = factor n * main n := by
  simp_rw [rescale p]
  rw [integral_const_mul,Measure.integral_comp_div,abs_of_nonneg (Nat.cast_nonneg _),smul_eq_mul]
  unfold factor main
  ring

theorem dominated : Integrable (profile 1) := by
  change Integrable (fun x => profile 1 x)
  simp_rw [rescale (by decide : 0 < 1)]
  simp only [Nat.cast_one,div_one]
  exact (HalfModes.finite (by norm_num : (0:ℝ) < 1)).const_mul _

theorem domination (n : ℕ) (x : ℝ) : ‖profile n x‖ ≤ profile 1 x := by
  rcases le_or_gt x 0 with k|k
  · simp [profile,pulse_zero 2 k]
  have u : x/(n:ℝ) ≤ x := by
    by_cases t : n = 0
    · simp [t,k.le]
    exact div_le_self k.le (by exact_mod_cast (show 1 ≤ n by omega))
  rw [profile,profile,Real.norm_of_nonneg
    (mul_nonneg (sqrt_nonneg _) (pulse_nonneg _ _)),Nat.cast_one,div_one]
  exact mul_le_mul_of_nonneg_right (sqrt_le_sqrt (by linarith only [u])) (pulse_nonneg ..)

theorem asymptotic :
    Tendsto (fun n : ℕ => factor n * main n) atTop (𝓝 (√(1/2) * (1/(16*π)))) := by
  have h : Tendsto (fun n => ∫ x, profile n x) atTop
      (𝓝 (∫ x : ℝ, √(1/2) * pulse 2 x)) := by
    apply tendsto_integral_of_dominated_convergence (profile 1) _ dominated
    · intro n
      exact Eventually.of_forall (domination n)
    · filter_upwards with x
      have a : Tendsto (fun n : ℕ => x/n + 1/2) atTop (𝓝 (1/2)) := by
        simpa only [zero_add] using ((tendsto_const_nhds (x := x)).div_atTop
          (tendsto_natCast_atTop_atTop (R := ℝ))).add_const (1/2:ℝ)
      exact a.sqrt.mul_const _
    · intro n
      exact (show Continuous (profile n) by unfold profile pulse;fun_prop).aestronglyMeasurable
  rw [integral_const_mul,mass] at h
  exact h.congr' (eventually_gt_atTop (0:ℕ) |>.mono fun _ e => integral e)

end Dipolar.PulseScaling
