module

public import Dipolar.TailCertificate
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Sign of the odd Taylor coefficients

After division by i³ the k-th power is increasing for k ≥ 3. All
negative terms in the bare contrast lie at indices at most h, while
the positive terms lie to the right of h. A single cubic comparison
therefore controls every higher order of the sinh series.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.WeightTails Dipolar.TailMoments Dipolar.HermiteWeights

namespace Dipolar.OddTail

variable {h L n k : ℕ} {t : ℝ}

theorem powers (w : 1 ≤ L) (l : L ≤ h) (a : 3 ≤ k) : 0 ≤ moment h L k := by
  let f := fun (r i : ℕ) => (i:ℝ)^r
  let c := (h:ℝ)^(k-3)
  have u (i : ℕ) : f k i = f 3 i * (i:ℝ)^(k-3) := by
    unfold f
    rw [← pow_add,Nat.add_sub_of_le a]
  have up (n : ℕ) (v : n ≤ h) : total n (f k) ≤ total n (f 3) * c := by
    unfold total
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    have g : i ≤ h := Nat.le_trans (Nat.le_of_lt_succ (mem_Ico.mp hi).2) v
    rw [u]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast g) _) (by unfold f;positivity)
  have diff (r : ℕ) : total (h+L) (f r) - total h (f r) =
      ∑ i ∈ Ico (h+1) (h+L+1), f r i := by
    rw [sub_eq_iff_eq_add',total,total]
    exact (sum_Ico_consecutive _ (by omega) (by omega)).symm
  have low : (total (h+L) (f 3) - total h (f 3)) * c ≤
      total (h+L) (f k) - total h (f k) := by
    rw [diff,diff,sum_mul]
    apply sum_le_sum
    intro i hi
    have g : h ≤ i := le_trans (Nat.le_succ h) (mem_Ico.mp hi).1
    rw [u]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast g) _) (by unfold f;positivity)
  have z : 0 ≤ (total (h+L) (f 3) - total h (f 3) - total (A h L) (f 3) -
      total (B h L) (f 3))*c :=
    mul_nonneg (TailCertificate.cubic w l) (by unfold c;positivity)
  have y (n : ℕ) : 0 ≤ total n (f k) := sum_nonneg fun _ _ => by unfold f;positivity
  change 0 ≤ total (h+L) (f k) - total h (f k) + 2*total L (f k) +
    2*total (L-1) (f k) - total (A h L) (f k) - total (B h L) (f k)
  linarith only [low,z,y L,y (L-1),up (A h L) (min_le_left h _),up (B h L) (min_le_left h _)]

def factor (h : ℕ) (t : ℝ) := 2*exp (-t)^(2*h) / scale h (exp (-t))
def term (h k : ℕ) (t : ℝ) := factor h t * t^k / k.factorial

theorem factor_pos (h : ℕ) (t : ℝ) : 0 < factor h t := by
  have q : 0 < scale h (exp (-t)) :=
    zero_lt_one.trans_le (scale_ge _ (exp_pos _).le)
  unfold factor
  positivity

theorem term_nonneg (h k : ℕ) (q : 0 ≤ t) : 0 ≤ term h k t :=
  div_nonneg (mul_nonneg (factor_pos h t).le (pow_nonneg q _)) (by positivity)

theorem hyperbolic (a : n ≤ 2*h) (t : ℝ) :
    atom h (exp (-t)) n = factor h t * sinh (n*t) := by
  rw [atom,factor,sinh_eq,← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,
    Nat.cast_sub a,Nat.cast_add,sub_mul,add_mul,mul_neg (n:ℝ),sub_neg_eq_add,
    exp_add,exp_add]
  ring

theorem one (a : n ≤ 2*h) (t : ℝ) :
    HasSum (fun j => term h (2*j+1) t * (n:ℝ)^(2*j+1)) (atom h (exp (-t)) n) := by
  rw [hyperbolic a]
  convert (hasSum_sinh (n*t)).mul_left (factor h t) using 1
  funext j
  rw [term,mul_pow]
  ring

theorem partial_sum (a : n ≤ 2*h) (t : ℝ) :
    HasSum (fun j => term h (2*j+1) t * total n (fun i => (i:ℝ)^(2*j+1)))
      (total n (atom h (exp (-t)))) := by
  simp only [total,mul_sum]
  exact hasSum_sum (fun i hi => one
    ((Nat.le_of_lt_succ (mem_Ico.mp hi).2).trans a) t)

theorem expansion (l : L ≤ h) (t : ℝ) :
    HasSum (fun j => term h (2*j+1) t * moment h L (2*j+1))
      (tails h L (exp (-t))) := by
  have u (n : ℕ) (a : n ≤ 2*h) := partial_sum a t
  have g := (((((u (h+L) (by omega)).sub (u h (by omega))).add
    ((u L (by omega)).mul_left 2)).add ((u (L-1) (by omega)).mul_left 2)).sub
      (u (A h L) (by unfold A;omega))).sub (u (B h L) (by unfold B;omega))
  convert g using 1 <;> try rfl
  funext j
  unfold moment contrast
  ring

theorem cut_series (w : 1 ≤ L) (l : L ≤ h) (q : 0 ≤ t) {n : ℕ} (a : 1 ≤ n) :
    ∑ j ∈ range n, term h (2*j+1) t * moment h L (2*j+1) ≤ tails h L (exp (-t)) := by
  have e := expansion l t
  rw [← e.tsum_eq,← e.summable.sum_add_tsum_nat_add n]
  apply le_add_of_nonneg_right
  exact tsum_nonneg fun j => mul_nonneg (term_nonneg _ _ q) (powers w l (by omega))

theorem truncation (w : 1 ≤ L) (l : L ≤ h) (q : 0 ≤ t) :
    term h 1 t * moment h L 1 + term h 3 t * moment h L 3 +
      term h 5 t * moment h L 5 + term h 7 t * moment h L 7 ≤ tails h L (exp (-t)) := by
  simpa only [sum_range_succ,sum_range_zero,zero_add] using cut_series w l q (n:=4) (by decide)

theorem rapid (w : 1 ≤ L) (l : L ≤ h) (q : 3 ≤ t) : 0 ≤ tails h L (exp (-t)) := by
  have p : 0 ≤ t := by linarith
  have e : term h 1 t ≤ term h 3 t := by
    have a : t*6 ≤ t^3 := by
      have u : 6 ≤ t^2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left u p]
    norm_num [term,Nat.factorial]
    nlinarith only [mul_le_mul_of_nonneg_left a (factor_pos h t).le]
  have r : term h 1 t * moment h L 1 + term h 3 t * moment h L 3 ≤ tails h L (exp (-t)) := by
    simpa only [sum_range_succ,sum_range_zero,zero_add] using cut_series w l p (n:=2) (by decide)
  linarith only [r,mul_nonneg (term_nonneg h 1 p) (TailCertificate.joint w l),
    mul_nonneg (sub_nonneg.mpr e) (powers w l (le_refl 3))]

theorem small_ratio (w : 1 ≤ L) (l : L ≤ h) {r : ℝ} (a : 0 < r) (b : r ≤ 1/400) :
    0 ≤ tails h L r := by
  have g : 3 ≤ -log r := by
    rw [le_neg,← exp_le_exp,exp_log a,exp_neg]
    have e : exp 3 ≤ 400 := by
      rw [show (3:ℝ) = (3:ℕ)*1 by norm_num,exp_nat_mul]
      have z := exp_one_lt_d9
      exact (pow_le_pow_left₀ (exp_pos _).le z.le _).trans (by norm_num)
    exact b.trans (by simpa only [one_div] using one_div_le_one_div_of_le (exp_pos _) e)
  simpa only [neg_neg,exp_log a] using rapid w l g

end Dipolar.OddTail
