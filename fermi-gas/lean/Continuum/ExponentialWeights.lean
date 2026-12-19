module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Positive powers of the exponential coefficients with a linear weight
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace Continuum.ExponentialWeights

def coefficient (z : ℂ) (n : ℕ) := z^n / n.factorial

theorem sum (z t : ℂ) :
    HasSum (fun n => coefficient z n * t^n) (Complex.exp (z*t)) := by
  rw [Complex.exp_eq_exp_ℂ]
  refine (NormedSpace.expSeries_div_hasSum_exp (z*t)).congr_fun fun n => ?_
  rw [coefficient,mul_pow,div_mul_eq_mul_div]

theorem absolute (z : ℂ) : Summable fun n => ‖coefficient z n‖ :=
  (NormedSpace.expSeries_div_hasSum_exp ‖z‖).summable.congr (fun n => by simp [coefficient])

theorem ratio (z : ℂ) (n : ℕ) :
    ‖coefficient z (n+1)‖ = ‖coefficient z n‖ * (‖z‖ / (n+1:ℝ)) := by
  simp only [coefficient,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    norm_div,norm_mul]
  rw [show ‖(n:ℂ)+1‖ = n+1 by
    norm_cast]
  rw [div_eq_mul_inv,mul_inv]
  ring

theorem weighted (z : ℂ) {q : ℝ} (p : 0 < q) (A : ℝ) :
    Summable fun n : ℕ => ‖coefficient z n‖^q * (n*A) := by
  suffices h : Summable fun n : ℕ => ‖coefficient z n‖^q * n by
    simpa only [mul_assoc] using h.mul_right A
  have t : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have v := ((tendsto_const_nhds (x := ‖z‖)).div_atTop t).rpow_const (Or.inr p.le)
  rw [Real.zero_rpow p.ne'] at v
  refine summable_of_ratio_norm_eventually_le (r := (1/2:ℝ)) (by norm_num) ?_
  filter_upwards [v.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    eventually_ge_atTop 1] with n k l
  change (‖z‖/((n:ℝ)+1))^q < 1/4 at k
  have e : (1:ℝ) ≤ n := by exact_mod_cast l
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    ratio,Real.mul_rpow (norm_nonneg _) (by positivity),Nat.cast_succ]
  calc
    _ ≤ ‖coefficient z n‖ ^ q * (1/4) * (2*n) := by gcongr; linarith
    _ = _ := by ring

end Continuum.ExponentialWeights
