module

public import Dipolar.GaussianDual

/-!
# A sharp bound on every finite second moment of the lattice Gaussian
-/

@[expose] public section
noncomputable section
open Real Filter Topology Finset
open Dipolar.GaussianProduct Dipolar.GaussianTheta
open Dipolar.GaussianDual (g total)
namespace Dipolar.GaussianMass

def moment (t : ℝ) (S : Finset ℤ) := ∑ k ∈ S, (k:ℝ)^2 * g t k

variable {t u r : ℝ}

theorem point (t u : ℝ) (k : ℤ) :
    (u-t) * ((k:ℝ)^2 * g u k) ≤ g t k - g u k := by
  have z := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((u-t)*(k:ℝ)^2))
    (exp_pos (-(k:ℝ)^2 * u)).le
  rw [← exp_add,show (u-t)*(k:ℝ)^2 + -(k:ℝ)^2*u = -(k:ℝ)^2*t by ring] at z
  unfold g
  linarith only [z]

theorem step (a : 0 < t) (b : t ≤ u) (c : u ≤ 2) (S : Finset ℤ) :
    (u-t) * moment u S ≤ √π/√t - √π/√u := by
  have z := GaussianDual.finite a
  have q := GaussianDual.finite (a.trans_le b)
  have l (k : ℤ) : 0 ≤ g t k - g u k :=
    le_trans (mul_nonneg (sub_nonneg.mpr b) (mul_nonneg (sq_nonneg _) (exp_pos _).le))
      (point t u k)
  rw [moment,mul_sum]
  refine (sum_le_sum (s:=S) (fun k _ => point t u k)).trans ?_
  have y := (z.sub q).sum_le_tsum S (fun k _ => l k)
  rw [z.tsum_sub q] at y
  exact y.trans (GaussianDual.increment a b c)

theorem shrink (a : 0 < u) (b : u ≤ 2) (p : 0 < r) (q : r < 1) (S : Finset ℤ) :
    r * (1+r) * u * √u * moment u S ≤ √π := by
  have z := step (show 0 < r^2*u by positivity)
    (mul_le_of_le_one_left a.le (by nlinarith)) b S
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq p.le] at z
  field_simp at z
  apply le_of_mul_le_mul_left _ (sub_pos.mpr q)
  linarith only [z]

theorem small (a : 0 < t) (b : t ≤ 2) (S : Finset ℤ) :
    t * √t * moment t S ≤ √π/2 := by
  have z : Tendsto (fun r : ℝ => r * (1+r) * t * √t * moment t S) (𝓝[<] (1:ℝ))
      (𝓝 ((1:ℝ)*(1+1)*t*√t*moment t S)) :=
    (show Continuous (fun r : ℝ => r * (1+r) * t * √t * moment t S) by fun_prop).continuousWithinAt
  have d : 1*(1+1)*t*√t*moment t S ≤ √π := by
    apply le_of_tendsto z
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
      with r h j
    exact shrink a b j h S
  linarith

theorem decays (p : 2 ≤ t) (k : ℤ) :
    t * √t * ((k:ℝ)^2 * g t k) ≤ 2 * √2 * ((k:ℝ)^2 * g 2 k) := by
  by_cases e : k = 0
  · simp [e]
  have q : 0 < t := by linarith
  have v : 1 ≤ (k:ℝ)^2 := by
    exact_mod_cast (show (1:ℤ) ≤ k^2 by rcases lt_or_gt_of_ne e with d|d <;> nlinarith)
  have h : √t ≤ √2 * (t/2) := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    exact ⟨by positivity,by nlinarith⟩
  have w : (t/2)^2 * g t k ≤ g 2 k := by
    have a : t/2 ≤ exp (t/2-1) := by linarith only [Real.add_one_le_exp (t/2-1)]
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) a 2)
      (exp_pos _).le)
    unfold g
    rw [pow_two,← exp_add,← exp_add,exp_le_exp]
    nlinarith only [mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr v)]
  have z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h q.le)
    (mul_nonneg (sq_nonneg (k:ℝ)) (show 0 ≤ g t k from (exp_pos _).le))
  linarith only [z,mul_le_mul_of_nonneg_left w (by positivity : (0:ℝ) ≤ 2*√2*(k:ℝ)^2)]

theorem bound (p : 0 < t) (S : Finset ℤ) : t * √t * moment t S ≤ √π/2 := by
  rcases le_total t 2 with a|a
  · exact small p a S
  apply le_trans _ (small (by norm_num : (0:ℝ)<2) le_rfl S)
  rw [moment,moment,mul_sum,mul_sum]
  exact sum_le_sum fun k _ => decays a k

end Dipolar.GaussianMass
