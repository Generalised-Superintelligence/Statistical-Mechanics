module

public import Continuum.Renyi

/-!
# Comparing entropy with number fluctuations

At any positive order the entropy dominates minus the logarithm
of the larger occupation probability. Above order one an upper
bound of the same form also holds.
-/

@[expose] public section
noncomputable section
open Real Set
open Continuum.Renyi
namespace Continuum.EntropyGap

variable {x y α : ℝ}

theorem low (p : 0 < α) (a : α < 1) (u : 0 ≤ x) (v : x ≤ y) :
    y^(α-1)*x ≤ x^α := by
  rcases u.eq_or_lt with e|w
  · simp [← e,zero_rpow p.ne']
  calc
    _ ≤ x^(α-1)*x := mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_nonpos w v (sub_nonpos.mpr a.le)) u
    _ = _ := by rw [rpow_sub_one w.ne',div_mul_cancel₀ _ w.ne']

theorem high (a : 1 < α) (u : 0 ≤ x) (v : x ≤ y) :
    x^α ≤ y^(α-1)*x := by
  rcases u.eq_or_lt with e|w
  · simp [← e,zero_rpow (zero_lt_one.trans a).ne']
  calc
    _ = x^(α-1)*x := by rw [rpow_sub_one w.ne',div_mul_cancel₀ _ w.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (rpow_le_rpow u v (sub_nonneg.mpr a.le)) u

theorem minimum (p : 0 < α) (u : 0 ≤ x) (v : x ≤ 1-x) :
    -log (1-x) ≤ entropy α x := by
  have h : 0 < 1-x := by linarith
  rcases lt_trichotomy α 1 with a|a|a
  · have t := low p a u v
    have r := low p a h.le (le_refl _)
    have w := log_le_log (rpow_pos_of_pos h (α-1))
      (show (1-x)^(α-1) ≤ x^α + (1-x)^α by linarith only [t,r])
    rw [log_rpow h] at w
    rw [entropy,ite_eq_right a.ne,le_div_iff₀ (sub_pos.mpr a)]
    linarith
  · rw [a,entropy,ite_eq_left rfl]
    rcases u.eq_or_lt with e|e
    · simp [← e]
    linarith only [mul_le_mul_of_nonneg_left (log_le_log e v) u]
  have t := high a u v
  have r := high a h.le (le_refl _)
  have l : 0 < x^α + (1-x)^α :=
    add_pos_of_nonneg_of_pos (rpow_nonneg u _) (rpow_pos_of_pos h _)
  have w := log_le_log l (show x^α + (1-x)^α ≤ (1-x)^(α-1) by linarith only [t,r])
  rw [log_rpow h] at w
  rw [entropy,ite_eq_right a.ne',le_div_iff_of_neg (sub_neg.mpr a)]
  linarith

theorem variance (p : 0 < α) (u : x ∈ Icc (0:ℝ) 1) : x*(1-x) ≤ entropy α x := by
  rcases le_total x (1-x) with v|v
  · apply le_trans _ (minimum p u.1 v)
    nlinarith only [log_le_sub_one_of_pos (show 0 < 1-x by linarith),sq_nonneg x]
  have h := minimum p (sub_nonneg.mpr u.2) (by rwa [sub_sub_cancel] : 1-x ≤ 1-(1-x))
  rw [sub_sub_cancel,reflect] at h
  nlinarith only [h,log_le_sub_one_of_pos (show 0 < x by linarith),sq_nonneg (1-x)]

theorem small (a : 1 < α) (u : 0 ≤ x) (v : x ≤ 1-x) :
    entropy α x ≤ 4*α/(α-1) * (x*(1-x)) := by
  have h : 0 < 1-x := by linarith
  have r := log_le_log (rpow_pos_of_pos h α) (le_add_of_nonneg_left (rpow_nonneg u α))
  rw [log_rpow h] at r
  have t : -log (1-x) ≤ 4*(x*(1-x)) := by
    apply le_of_mul_le_mul_left _ h
    have w := Renyi.loss h.le
    have j := mul_le_mul_of_nonneg_left (show 1 ≤ 4*((1-x)*(1-x)) by
      nlinarith [sq_nonneg (x-1/2)]) u
    linarith only [w,j]
  rw [entropy,ite_eq_right a.ne',show 1-α = -(α-1) by ring,div_neg,
    ← neg_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr a.le)
  linarith only [r,mul_le_mul_of_nonneg_left t (zero_lt_one.trans a).le]

theorem upper (a : 1 < α) (u : x ∈ Icc (0:ℝ) 1) :
    entropy α x ≤ 4*α/(α-1) * (x*(1-x)) := by
  rcases le_total x (1-x) with v|v
  · exact small a u.1 v
  have h := small a (sub_nonneg.mpr u.2) (by rwa [sub_sub_cancel] : 1-x ≤ 1-(1-x))
  rwa [sub_sub_cancel,reflect,mul_comm (1-x)] at h

end Continuum.EntropyGap
