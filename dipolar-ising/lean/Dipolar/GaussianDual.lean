module

public import Dipolar.MixedOrder
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# A monotone remainder in the Poisson formula for the discrete Gaussian
-/

@[expose] public section
noncomputable section
open Real Filter Topology Finset
open Dipolar.GaussianProduct Dipolar.GaussianTheta
namespace Dipolar.GaussianDual

def g (t : ℝ) (k : ℤ) := exp (-(k:ℝ)^2 * t)
def total (t : ℝ) := ∑' k : ℤ, g t k
def dual (t : ℝ) (k : ℤ) := √π/√t * g (π^2/t) k

variable {t u : ℝ}

theorem gaussian_eq (t : ℝ) (k : ℤ) : gaussian (exp (-t)) k = g t k := by
  rw [MixedSymbol.gaussian_exp,g,neg_mul]

theorem finite (p : 0 < t) : Summable (g t) := by
  simpa only [show gaussian (exp (-t)) = g t by funext;apply gaussian_eq] using
    gaussian_sum (exp_pos (-t)) (exp_lt_one_iff.mpr (by linarith : -t < 0))

theorem solve (p : 0 < t) : HasSum (dual t) (total t) := by
  have e := Real.tsum_exp_neg_mul_int_sq (div_pos p pi_pos)
  have f (n : ℤ) : -π * (t/π) * (n:ℝ)^2 = -(n:ℝ)^2 * t := by field_simp
  have j (n : ℤ) : -π / (t/π) * (n:ℝ)^2 = -(n:ℝ)^2 * (π^2/t) := by field_simp
  simp_rw [f,j,← Real.sqrt_eq_rpow,Real.sqrt_div p.le,one_div,inv_div] at e
  rw [total]
  unfold g
  rw [e]
  exact (finite (show 0 < π^2/t by positivity)).hasSum.mul_left _

theorem move (a : 0 < t) (b : t ≤ u) (c : u ≤ 2) (k : ℤ) (e : k ≠ 0) :
    dual t k ≤ dual u k := by
  have h := a.trans_le b
  have p : u ≤ (k:ℝ)^2 * π^2 := by
    have r : (1:ℝ) ≤ (k:ℝ)^2 := by
      exact_mod_cast (show (1:ℤ) ≤ k^2 by rcases (show k ≤ -1 ∨ 1 ≤ k by omega) with f|f <;> nlinarith)
    nlinarith only [c,mul_le_mul_of_nonneg_right r (sq_nonneg π),pi_gt_three]
  have d : u/t ≤ exp (-(k:ℝ)^2*(π^2/u) - -(k:ℝ)^2*(π^2/t)) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr p)]
  rw [Real.exp_sub,le_div_iff₀ (exp_pos _)] at d
  have v : √u/√t ≤ u/t := by
    rw [← Real.sqrt_div h.le]
    have r : 1 ≤ u/t := (one_le_div a).mpr b
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have z := (mul_le_mul_of_nonneg_right v (exp_pos _).le).trans d
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at z
  unfold dual g
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left z (Real.sqrt_nonneg π)]

theorem increment (a : 0 < t) (b : t ≤ u) (c : u ≤ 2) :
    total t - total u ≤ √π/√t - √π/√u := by
  have h := a.trans_le b
  have l := solve a
  have r := solve h
  have d := (l.sub r)
  have i (k : ℤ) : dual t k - dual u k ≤ if k = 0 then √π/√t - √π/√u else 0 := by
    by_cases e : k = 0
    · simp [e,dual,g]
    rw [ite_eq_right e]
    exact sub_nonpos.mpr (move a b c k e)
  have w : Summable (fun k : ℤ => if k = 0 then √π/√t - √π/√u else 0) :=
    summable_of_ne_finset_zero (s:={0}) (fun j e => ite_eq_right (by simpa using e))
  simpa only [d.tsum_eq,tsum_ite_eq] using d.summable.tsum_le_tsum i w

end Dipolar.GaussianDual
