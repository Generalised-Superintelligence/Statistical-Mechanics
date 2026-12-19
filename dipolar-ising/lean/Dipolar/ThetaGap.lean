module

public import Dipolar.GaussianTheta

/-!
# A quantitative minimum for the circle heat kernel

For q at most 3/8 the first factor gives enough angular separation
even after paying for all remaining factors. The argument gives a
uniform constant using only a geometric series.
-/

@[expose] public section
noncomputable section
open Real Filter Topology
open Dipolar.GaussianProduct Dipolar.GaussianTheta
namespace Dipolar.ThetaGap

variable {q : ℝ}

def tail (q : ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, factor q (i+1)
def initial (q x : ℝ) := 2*q*(1+cos x)/(1+q^2)

theorem tail_bound (p : 0 < q) (small : q ≤ 3/8) (n : ℕ) :
    0 ≤ tail q n ∧ tail q n ≤ 1/16 := by
  have lt : q^2 < 1 := by nlinarith
  have s : HasSum (fun i => factor q (i+1)) (q^3 * (1-q^2)⁻¹) := by
    refine ((hasSum_geometric_of_lt_one (sq_nonneg q) lt).mul_left (q^3)).congr_fun fun i => ?_
    rw [factor,pow_succ]; ring
  refine ⟨Finset.sum_nonneg (fun _ _ => (factor_pos p _).le),?_⟩
  refine (s.summable.sum_le_tsum _ (fun _ _ => (factor_pos p _).le)).trans ?_
  rw [s.tsum_eq,← div_eq_mul_inv,div_le_iff₀ (sub_pos.mpr lt)]
  linarith only [pow_le_pow_left₀ p.le small 3,pow_le_pow_left₀ p.le small 2]

theorem central_growth (p : 0 < q) (lt : q < 1) (n : ℕ) :
    coeff q (n+1) 0 ≤ (1+factor q n)^2 * coeff q n 0 := by
  have le : coeff q n 1 ≤ coeff q n 0 := by
    have hi := majorant_nat p lt n 1
    simp only [Nat.cast_one,gaussian,Int.natAbs_one,one_pow,pow_one] at hi
    exact (div_le_one (central p n)).mp (hi.trans lt.le)
  rw [coeff,zero_sub,even,zero_add]
  linarith only [mul_le_mul_of_nonneg_left le (factor_pos p n).le]

theorem raw_growth (p : 0 < q) (lt : q < 1) (x : ℝ) (n : ℕ) :
    (1-factor q n)^2 * (raw q n x - raw q n π) ≤ raw q (n+1) x - raw q (n+1) π := by
  have r := finite_minimum p lt n x
  have h : 0 ≤ raw q n x := r.1.trans r.2
  have e := mul_nonneg (mul_nonneg (factor_pos p n).le
    (show 0 ≤ 1+cos x by linarith [neg_one_le_cos x])) h
  rw [product_step p lt,product_step p lt,multiplier,multiplier,cos_pi]
  linarith only [e]

theorem loss (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (1-4*(s+t))*(1+t)^2 ≤ (1-t)^2*(1-4*s) := by
  linarith only [show 0 ≤ s*t by positivity,show 0 ≤ t^2 by positivity,
    show 0 ≤ t^3 by positivity]

theorem finite (p : 0 < q) (small : q ≤ 3/8) (x : ℝ) (n : ℕ) :
    (1-4*tail q n) * (initial q x * coeff q (n+1) 0) ≤
      raw q (n+1) x - raw q (n+1) π := by
  have lt : q < 1 := by linarith
  have a : 0 ≤ initial q x := div_nonneg
    (mul_nonneg (by positivity) (by linarith [neg_one_le_cos x])) (by positivity)
  induction n with
  | zero =>
    rw [product_step p lt,product_step p lt,raw_zero,raw_zero,multiplier,multiplier,cos_pi]
    norm_num [coeff,initial,tail,factor]
    field_simp
    linarith
  | succ n ih =>
    have e : tail q (n+1) = tail q n + factor q (n+1) := Finset.sum_range_succ _ _
    have nonneg : 0 ≤ 1-4*tail q (n+1) := by linarith only [(tail_bound p small (n+1)).2]
    refine le_trans ?_ (raw_growth p lt x (n+1))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sq_nonneg _))
    have bound := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (central_growth p lt (n+1)) a) nonneg
    refine bound.trans ?_
    have u := mul_le_mul_of_nonneg_right
      (loss (tail q n) (factor q (n+1)) (tail_bound p small n).1 (factor_pos p _).le)
      (mul_nonneg a (central p (n+1)).le)
    rw [e]
    linarith only [u]

theorem strong (p : 0 < q) (small : q ≤ 3/8) (x : ℝ) :
    (5/4:ℝ)*q*(1+cos x) ≤ theta q x - theta q π := by
  have lt : q < 1 := by linarith
  have g := (converges p lt x).sub (converges p lt π)
  refine ge_of_tendsto g ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [stage,stage,← sub_div]
  have num : 0 ≤ q*(1+cos x) := mul_nonneg p.le (by linarith [neg_one_le_cos x])
  have b : (5/4:ℝ)*q*(1+cos x) ≤ (1-4*tail q k) * initial q x := by
    rw [initial,← mul_div_assoc,le_div_iff₀ (by positivity : 0 < 1+q^2)]
    have r : 5/4 * (1+q^2) ≤ (1-4*tail q k)*2 := by
      linarith only [pow_le_pow_left₀ p.le small 2,(tail_bound p small k).2]
    linarith only [mul_le_mul_of_nonneg_right r num]
  refine (le_div_iff₀ (central p _)).mpr ?_
  exact (mul_le_mul_of_nonneg_right b (central p _).le).trans
    (by simpa only [mul_assoc] using finite p small x k)

end Dipolar.ThetaGap
