module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section
noncomputable section
namespace Lattice.CrossBalance

open Real

def scale (T : ℝ) := max 1 (T ^ (-(3/4):ℝ))

theorem scale_one (T : ℝ) : 1 ≤ scale T := le_max_left _ _

theorem scale_small {T : ℝ} (ht : 0 < T) (hT : T ≤ 1) :
    scale T = T ^ (-(3/4):ℝ) := by
  exact max_eq_right (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht hT (by norm_num))

theorem scale_large {T : ℝ} (ht : 1 ≤ T) : scale T = 1 := by
  refine max_eq_left ?_
  calc
    T ^ (-(3/4):ℝ) ≤ T ^ (0:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
    _ = 1 := Real.rpow_zero _

theorem scale_error {T : ℝ} (ht : 0 < T) :
    1 / (scale T) ^ (1/3:ℝ) ≤ T ^ (1/4:ℝ) := by
  by_cases hT : T ≤ 1
  · rw [scale_small ht hT, ← Real.rpow_mul ht.le,
      show (-(3/4):ℝ)*(1/3:ℝ) = -(1/4) by norm_num, Real.rpow_neg ht.le]
    simp
  · rw [scale_large (le_of_not_ge hT), Real.one_rpow, div_one]
    exact Real.one_le_rpow (le_of_not_ge hT) (by norm_num)

theorem scale_shift {T T0 : ℝ} (ht : 0 < T) (hT0 : T ≤ T0) :
    scale T * T ≤ max 1 T0 * T ^ (1/4:ℝ) := by
  by_cases hT : T ≤ 1
  · rw [scale_small ht hT, ← Real.rpow_add_one ht.ne',
      show (-(3/4):ℝ)+1 = 1/4 by norm_num]
    exact le_mul_of_one_le_left (Real.rpow_nonneg ht.le _) (le_max_left _ _)
  · rw [scale_large (le_of_not_ge hT), one_mul]
    have hpow : 1 ≤ T ^ (1/4:ℝ) := Real.one_le_rpow (le_of_not_ge hT) (by norm_num)
    exact (hT0.trans (le_max_right 1 T0)).trans
      (le_mul_of_one_le_right ((zero_le_one : (0:ℝ) ≤ 1).trans (le_max_left _ _)) hpow)

def mismatch (B J ψ : ℝ → ℝ) (a b L T : ℝ) :=
    B T + J (L*T) - (a * log L + b - ψ (L*T))

theorem mismatch_const {B J ψ : ℝ → ℝ} {a b L R T : ℝ}
    (hJ : ∀ r s : ℝ, 0 < r → 0 < s →
      J r - J s = a*log (r/s) - (ψ r - ψ s))
    (hL : 0 < L) (hR : 0 < R) (hT : 0 < T) :
    mismatch B J ψ a b L T = mismatch B J ψ a b R T := by
  have h := hJ (L*T) (R*T) (mul_pos hL hT) (mul_pos hR hT)
  rw [Real.log_div (mul_ne_zero hL.ne' hT.ne') (mul_ne_zero hR.ne' hT.ne'),
    Real.log_mul hL.ne' hT.ne', Real.log_mul hR.ne' hT.ne'] at h
  unfold mismatch
  linarith

theorem mismatch_bound_at_scale {Q : ℝ → ℝ → ℝ} {B J ψ : ℝ → ℝ}
    {a b C1 C2 C3 C4 R T : ℝ}
    (hQ : ∀ L ≥ 1, ∀ T > 0, |Q L T - (B T+J (L*T))| ≤ C1/L^(1/3:ℝ))
    (hQ0 : ∀ L ≥ 1, |Q L 0 - (a*log L+b)| ≤ C2/L^(1/3:ℝ))
    (hshift : ∀ L ≥ 1, ∀ T > 0, |Q L T - Q L 0| ≤ C3*L*T)
    (hψ : ∀ r > 0, |ψ r| ≤ C4*r)
    (hR : 1 ≤ R) (ht : 0 < T) :
    |mismatch B J ψ a b R T| ≤
      (C1+C2)/(R^(1/3:ℝ)) + (C3+C4)*(R*T) := by
  have h1 := hQ R hR T ht
  have h2 := hQ0 R hR
  have h3 := hshift R hR T ht
  have h4 := hψ (R*T) (mul_pos (lt_of_lt_of_le zero_lt_one hR) ht)
  have he : mismatch B J ψ a b R T =
      -(Q R T - (B T+J (R*T))) + (Q R T-Q R 0) +
        (Q R 0-(a*log R+b)) + ψ (R*T) := by
    unfold mismatch
    ring
  rw [he]
  have h13 : |-(Q R T - (B T+J (R*T))) + (Q R T-Q R 0)| ≤
      C1/R^(1/3:ℝ) + C3*R*T := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    exact add_le_add h1 h3
  have h132 : |-(Q R T - (B T+J (R*T))) + (Q R T-Q R 0) +
        (Q R 0-(a*log R+b))| ≤ C1/R^(1/3:ℝ) + C3*R*T + C2/R^(1/3:ℝ) :=
    (abs_add_le _ _).trans (add_le_add h13 h2)
  refine (abs_add_le _ _).trans ((add_le_add h132 h4).trans (le_of_eq ?_))
  rw [add_div]
  ring

end Lattice.CrossBalance
