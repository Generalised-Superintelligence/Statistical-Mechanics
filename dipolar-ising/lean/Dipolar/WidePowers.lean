module

public import Dipolar.WideProfile
public import Dipolar.WeightTails
public import Dipolar.EdgeIntervals

/-!
# Identifying the scaled coefficient profiles

For a short jump the subtracted inverse square has an elementary
transform. The remaining numerator is a positive sum of shifted
powers. The two shifts are bounded by replacing the reciprocal width.
-/

@[expose] public section
noncomputable section
open Dipolar.TailMoments (width)
open Real Dipolar.WideScale Dipolar.ScaledMoment Dipolar.WideProfile
open Dipolar.HermiteWeights Dipolar.WeightTails

namespace Dipolar.WidePowers

def twin (m y u r : ℝ) := T m (y+u) r + T m (y-u) r
def num (m s u r : ℝ) :=
  4 * T m (2+s) r + twin m (2+s) u r +
  (2 * (twin m (3+s) (u*2⁻¹) r + twin m (3-s) (u*2⁻¹) r) +
  (T m (4+s) r + T m (4-s) r))
def last (m s r : ℝ) := T m (2-s) r - T m (2+s) r

variable {m s u v y r : ℝ} {h n : ℕ}

theorem dim (h : ℕ) : 0 < width h := by unfold width;positivity

theorem factor (p : 0 < r) (q : r < 1) (w : 20 ≤ h) :
    (low:ℝ) ≤ P (base (width h) r) * scale h r ∧
    P (base (width h) r) * scale h r ≤ (high:ℝ) := by
  have e := enclosure w (neg_pos.mpr (log_neg p q))
  rwa [neg_neg,exp_log p,neg_mul_neg] at e

theorem identifies (p : 0 < r) (e : m*y-1 = (n:ℝ)) : T m y r = r^n := by
  rw [T,e,exp_nat_mul,exp_log p]

theorem long_jump (p : 0 < r) (w : 1 ≤ n) (l : n ≤ h) :
    raw h (2*h+1-n) r * scale h r = last (width h) (n/width h) r := by
  have t := dim h
  have i : width h*(2-n/width h)-1 = ((2*h-n:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
    unfold width
    ring
  have j : width h*(2+n/width h)-1 = ((2*h+n:ℕ):ℝ) := by
    push_cast
    field_simp
    unfold width
    ring
  have a := lt_of_lt_of_le zero_lt_one (scale_ge h p.le)
  rw [components h p (by omega),show 2*h+1-(2*h+1-n)=n by omega,
    show h+1-(2*h+1-n)=0 by omega,show h-(2*h+1-n)=0 by omega,
    last,identifies p i,identifies p j]
  simp only [atom,Nat.sub_zero,sub_self,zero_div,mul_zero,add_zero]
  exact div_mul_cancel₀ _ a.ne'


set_option maxHeartbeats 700000 in
theorem short_jump (p : 0 < r) (w : 1 ≤ n) (l : n ≤ h) :
    (r^(n-1)-raw h n r) * scale h r =
      num (width h) (n / width h) (1/width h) r := by
  have t := dim h
  have z : (0:ℝ) < n := by exact_mod_cast w
  have e (y : ℝ) (k : ℕ) (i : width h*y-1=k) : T (width h) y r = r^k := identifies p i
  have a := lt_of_lt_of_le zero_lt_one (scale_ge h p.le)
  rw [components h p w]
  unfold num twin
  rw [e _ (2*h+n) (by push_cast;field_simp;unfold width;ring),
    e _ (2*h+n+1) (by push_cast;field_simp;unfold width;ring),
    e _ (2*h+n-1) (by rw [Nat.cast_sub (by omega)];push_cast;field_simp;unfold width;ring),
    e _ (3*h+n+1) (by push_cast;field_simp;unfold width;ring),
    e _ (3*h+n) (by push_cast;field_simp;unfold width;ring),
    e _ (3*h+1-n) (by rw [Nat.cast_sub (by omega)];push_cast;field_simp;unfold width;ring),
    e _ (3*h-n) (by rw [Nat.cast_sub (by omega)];push_cast;field_simp;unfold width;ring),
    e _ (4*h+n+1) (by push_cast;field_simp;unfold width;ring),
    e _ (4*h+1-n) (by rw [Nat.cast_sub (by omega)];push_cast;field_simp;unfold width;ring)]
  unfold atom
  rw [show 2*h-(2*h+1-n)=n-1 by omega,show 2*h+(2*h+1-n)=4*h+1-n by omega,
    show 2*h-(h+1-n)=h+(n-1) by omega,show 2*h+(h+1-n)=3*h+1-n by omega,
    show 2*h-(h-n)=h+n by omega,show 2*h+(h-n)=3*h-n by omega]
  field_simp
  rw [show 2*h+n-1=2*h+(n-1) by omega,show n=(n-1)+1 from (Nat.sub_add_cancel w).symm]
  simp only [Nat.add_sub_cancel,scale,pow_add,mul_comm (2:ℕ) h,mul_comm (3:ℕ) h,
    mul_comm (4:ℕ) h,pow_mul,pow_one]
  ring

theorem twin_mono (p : 0 < m) (i : 0 ≤ u) (j : u ≤ v) (y r : ℝ) :
    twin m y u r ≤ twin m y v r := by
  have e (x : ℝ) : twin m y x r = 2 * T m y r * cosh (m*x*log r) := by
    rw [twin,T,T,T,cosh_eq]
    rw [show (m*(y+x)-1)*log r = (m*y-1)*log r + m*x*log r by ring,
      show (m*(y-x)-1)*log r = (m*y-1)*log r + -(m*x*log r) by ring,exp_add,exp_add]
    ring
  rw [e,e]
  apply mul_le_mul_of_nonneg_left _ (by unfold T;positivity)
  rw [← cosh_abs,← cosh_abs (m*v*log r)]
  have k {a b : ℝ} (a₀ : 0 ≤ a) (h : a ≤ b) : cosh a ≤ cosh b := by
    have i := exp_le_exp.mpr h
    have j := one_le_exp_iff.mpr a₀
    have g : 1 ≤ exp a * exp b := one_le_mul_of_one_le_of_one_le j (j.trans i)
    rw [cosh_eq,cosh_eq,exp_neg,exp_neg]
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr i) (sub_nonneg.mpr g)]
  apply k (abs_nonneg _)
  rw [abs_mul,abs_mul (m*v),abs_of_nonneg (mul_nonneg p.le i),
    abs_of_nonneg (mul_nonneg p.le (i.trans j))]
  gcongr

theorem mono (p : 0 < m) (i : 0 ≤ u) (j : u ≤ v) (s r : ℝ) :
    num m s u r ≤ num m s v r := by
  have l : 0 ≤ u*2⁻¹ := by positivity
  have k := mul_le_mul_of_nonneg_right j (by norm_num : (0:ℝ) ≤ 2⁻¹)
  unfold num
  linarith only [twin_mono p i j (2+s) r,twin_mono p l k (3+s) r,
    twin_mono p l k (3-s) r]

end Dipolar.WidePowers
