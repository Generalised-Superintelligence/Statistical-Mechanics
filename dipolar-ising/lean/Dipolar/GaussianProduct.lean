module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Gaussian weights from a finite product

The coefficient array starts at the point mass at zero. Step n
multiplies the Laurent polynomial by (1+t z)(1+t/z) with t=q^(2n+1).
An adjacent-coefficient identity gives both the limiting normalized
coefficients and a summable majorant. This avoids taking a logarithmic
derivative of an infinite product.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace Dipolar.GaussianProduct

def factor (q : ℝ) (n : ℕ) := q * (q^2)^n
def ratio (q : ℝ) (k : ℤ) := q * (q^2)^k

def coeff (q : ℝ) : ℕ → ℤ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | n+1, k => (1+(factor q n)^2) * coeff q n k +
      factor q n * (coeff q n (k-1) + coeff q n (k+1))

def normalized (q : ℝ) (n : ℕ) (k : ℤ) := coeff q n k / coeff q n 0

def gaussian (q : ℝ) (k : ℤ) := q^(k.natAbs^2)

variable {q : ℝ}

theorem factor_succ (q : ℝ) (n : ℕ) : factor q (n+1) = q^2 * factor q n := by
  rw [factor,factor,pow_succ]; ring

theorem factor_pos (p : 0 < q) (n : ℕ) : 0 < factor q n := by unfold factor; positivity

theorem factor_lt (p : 0 < q) (lt : q < 1) (n : ℕ) : factor q n < 1 :=
  (mul_le_of_le_one_right p.le (pow_le_one₀ (sq_nonneg _) (pow_le_one₀ p.le lt.le))).trans_lt lt

theorem coeff_nonnegative (p : 0 < q) (n : ℕ) (k : ℤ) : 0 ≤ coeff q n k := by
  induction n generalizing k with
  | zero => simp [coeff]; split <;> norm_num
  | succ n ih =>
    rw [coeff]
    exact add_nonneg (mul_nonneg (by positivity) (ih k))
      (mul_nonneg (factor_pos p n).le (add_nonneg (ih _) (ih _)))

theorem central (p : 0 < q) (n : ℕ) : 0 < coeff q n 0 := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    rw [coeff]
    exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) ih)
      (mul_nonneg (factor_pos p n).le (add_nonneg (coeff_nonnegative p _ _) (coeff_nonnegative p _ _)))

theorem even (q : ℝ) (n : ℕ) (k : ℤ) : coeff q n (-k) = coeff q n k := by
  induction n generalizing k with
  | zero => simp [coeff]
  | succ n ih =>
    rw [coeff,coeff,show -k-1 = -(k+1) by omega,show -k+1 = -(k-1) by omega,
      ih k,ih (k+1),ih (k-1),add_comm (coeff q n (k+1))]

theorem ratio_succ (p : 0 < q) (k : ℤ) : ratio q (k+1) = q^2 * ratio q k := by
  rw [ratio,ratio,zpow_add₀ (by positivity),zpow_one]; ring

private theorem advance (a b c d t u Q : ℝ)
    (prev : (Q - t*u)*b = (u - t*Q)*a)
    (cur : (1-t*u)*c = (u-t)*b)
    (after : (1-t*(Q*u))*d = (Q*u-t)*c) :
    (1-Q*t*u) * ((1+t^2)*c+t*(b+d)) =
      (u-Q*t) * ((1+t^2)*b+t*(a+c)) := by
  linear_combination t * prev + (1+Q*t^2) * cur + t * after

theorem adjacent (p : 0 < q) (n : ℕ) (k : ℤ) :
    (1 - factor q n * ratio q k) * coeff q n (k+1) =
      (ratio q k - factor q n) * coeff q n k := by
  induction n generalizing k with
  | zero =>
    by_cases z : k = 0
    · simp [z,coeff,ratio,factor]
    by_cases a : k+1 = 0
    · have m : k = -1 := by omega
      rw [m]
      norm_num [ratio,coeff,factor]
      field_simp; ring
    simp [coeff,z,a]
  | succ n ih =>
    have prior := ih (k-1)
    rw [sub_add_cancel] at prior
    have eq : ratio q k = q^2 * ratio q (k-1) := by
      simpa only [sub_add_cancel] using ratio_succ p (k-1)
    have prev : (q^2 - factor q n * ratio q k)*coeff q n k =
        (ratio q k - factor q n * q^2) * coeff q n (k-1) := by
      rw [eq]
      linear_combination q^2 * prior
    have after := ih (k+1)
    rw [ratio_succ p k] at after
    rw [coeff,coeff,add_sub_cancel_right,factor_succ]
    exact advance _ _ _ _ _ _ _ prev (ih k) after

theorem gaussian_next (q : ℝ) (k : ℕ) :
    gaussian q (↑(k+1:ℕ)) = factor q k * gaussian q k := by
  simp only [gaussian,Int.natAbs_natCast,factor,← pow_mul]
  rw [show (k+1)^2 = 1 + 2*k + k^2 by ring,pow_add,pow_add,pow_one]

theorem step (p : 0 < q) (lt : q < 1) (n k : ℕ) :
    normalized q n (↑(k+1:ℕ)) =
    (factor q k - factor q n) / (1 - factor q n * factor q k) * normalized q n k := by
  have e := adjacent p n k
  have r : ratio q k = factor q k := by rw [ratio,zpow_natCast,factor]
  rw [r] at e
  have d : 0 < 1 - factor q n * factor q k := sub_pos.mpr
    ((mul_le_of_le_one_right (factor_pos p n).le (factor_lt p lt k).le).trans_lt (factor_lt p lt n))
  rw [normalized,normalized,Nat.cast_succ,← mul_div_assoc,div_mul_eq_mul_div,← e,
    mul_div_cancel_left₀ _ d.ne']

theorem majorant_nat (p : 0 < q) (lt : q < 1) (n k : ℕ) :
    normalized q n k ≤ gaussian q k := by
  induction k with
  | zero => simp [normalized,gaussian,(central p n).ne']
  | succ k ih =>
    rw [step p lt,gaussian_next]
    have a := factor_pos p n
    have b := factor_pos p k
    have c := factor_lt p lt n
    have d := factor_lt p lt k
    have den : 0 < 1 - factor q n * factor q k :=
      sub_pos.mpr ((mul_le_of_le_one_right a.le d.le).trans_lt c)
    refine mul_le_mul ?_ ih (div_nonneg (coeff_nonnegative p _ _) (central p n).le) b.le
    apply (div_le_iff₀ den).mpr
    linarith only [mul_le_mul_of_nonneg_left (pow_le_one₀ b.le d.le (n := 2)) a.le]

theorem normalized_even (q : ℝ) (n : ℕ) (k : ℤ) :
    normalized q n (-k) = normalized q n k := by rw [normalized,normalized,even]

theorem majorant (p : 0 < q) (lt : q < 1) (n : ℕ) (k : ℤ) :
    |normalized q n k| ≤ gaussian q k := by
  rw [abs_of_nonneg (show 0 ≤ normalized q n k from
    div_nonneg (coeff_nonnegative p _ _) (central p n).le)]
  rcases le_total 0 k with h|h
  · exact (Int.natAbs_of_nonneg h) ▸ majorant_nat p lt n k.natAbs
  · rw [← normalized_even,show gaussian q k = gaussian q (-k) by simp [gaussian]]
    have e := majorant_nat p lt n (-k).natAbs
    rwa [Int.natAbs_of_nonneg (neg_nonneg.mpr h)] at e

theorem coefficient_limit_nat (p : 0 < q) (lt : q < 1) (k : ℕ) :
    Tendsto (fun n => normalized q n k) atTop (𝓝 (gaussian q k)) := by
  have z : Tendsto (factor q) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => q * (q^2)^n) atTop (𝓝 0)
    have less : q^2 < 1 := by nlinarith
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg q) less).const_mul q
  induction k with
  | zero =>
    simp only [normalized,Nat.cast_zero,div_self (central p _).ne',gaussian,
      Int.natAbs_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,pow_zero]
    exact tendsto_const_nhds
  | succ k ih =>
    simp_rw [step p lt _ k,gaussian_next]
    have r := ((tendsto_const_nhds (x := factor q k)).sub z).div
      ((tendsto_const_nhds (x := (1:ℝ))).sub (z.mul_const (factor q k))) (by simp)
    simpa only [zero_mul,sub_zero,div_one,Pi.div_def] using r.mul ih

theorem coefficient_limit (p : 0 < q) (lt : q < 1) (k : ℤ) :
    Tendsto (fun n => normalized q n k) atTop (𝓝 (gaussian q k)) := by
  rcases le_total 0 k with h|h
  · have e := coefficient_limit_nat p lt k.natAbs
    rwa [Int.natAbs_of_nonneg h] at e
  · have e := coefficient_limit_nat p lt (-k).natAbs
    rw [Int.natAbs_of_nonneg (neg_nonneg.mpr h)] at e
    simpa only [normalized_even,gaussian,Int.natAbs_neg] using e

theorem gaussian_sum (p : 0 < q) (lt : q < 1) : Summable (gaussian q) := by
  have s : Summable fun n : ℕ => q^(n^2) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      (summable_geometric_of_lt_one p.le lt)
    exact pow_le_pow_of_le_one p.le lt.le (by nlinarith)
  simpa only [summable_int_iff_summable_nat_and_neg,gaussian,Int.natAbs_neg,
    Int.natAbs_natCast,and_self] using s

theorem coeff_sum (p : 0 < q) (lt : q < 1) (n : ℕ) : Summable (coeff q n) := by
  refine ((gaussian_sum p lt).mul_right (coeff q n 0)).of_norm_bounded fun k => ?_
  rw [Real.norm_eq_abs,← div_le_iff₀ (central p n)]
  simpa only [normalized,abs_div,abs_of_pos (central p n)] using majorant p lt n k

end Dipolar.GaussianProduct
