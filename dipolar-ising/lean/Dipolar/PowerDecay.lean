module

public import Dipolar.PowerTaylor
public import Dipolar.Exponent
public import Dipolar.FiniteFilter

/-!
# Cubic and first moments after spatial differencing for every exponent above 5/2
-/

@[expose] public section
noncomputable section
open Filter Dipolar.PlaneKernel Dipolar.LatticeDecay
namespace Dipolar.PowerDecay

variable (P : Exponent)

def model (a z : Site) := P.interaction a * PowerTaylor.poly (-(P.s/2)) (change a z)

theorem degree (a : Site) : DifferenceDegree.degree 4 (model P a) := by
  let t := -(P.s/2)
  let f := change a
  have h : DifferenceDegree.degree 2 f := DifferenceDegree.normalized a
  have e : model P a = fun x => P.interaction a *
      ((1 + t * f x) + (t*(t-1)/2) * (f x)^2) := rfl
  rw [e]
  open DifferenceDegree in
    exact DifferenceDegree.scale (add (add (const 4 1)
      (DifferenceDegree.scale (raise h (by decide)) _)) (DifferenceDegree.scale (sq h) _)) _

theorem factor {a z : Site} (h : a ≠ 0) :
    P.interaction (a+z) = P.interaction a * (1+change a z)^(-(P.s/2)) := by
  have p := radius_pos h
  have r : 1 + change a z = radiusSq (a+z) / radiusSq a := by
    unfold change
    field_simp
    ring
  rw [Exponent.interaction,Exponent.interaction,r,
    ← Real.mul_rpow p.le (div_nonneg (by unfold radiusSq; positivity) p.le),
    mul_div_cancel₀ _ p.ne']

theorem third (z : Site) : Fast 3 (fun a => P.interaction (a+z) - model P a z) := by
  let t := -(P.s/2)
  refine (P.summable.mul_right (PowerTaylor.third t * (price z)^3)).of_norm_bounded_eventually ?_
  filter_upwards [small z] with a s
  have n := positive a
  have p := P.nonnegative a
  rw [Real.norm_eq_abs,abs_of_nonneg
    (by positivity : 0 ≤ scale a ^ 3 * |P.interaction (a+z)-model P a z|),
    model,factor P s.1,← mul_sub,abs_mul,abs_of_nonneg p]
  have v := mul_le_mul_of_nonneg_left (PowerTaylor.quadratic (t := t)
    (by unfold t; linarith [P.pos]) s.2) (show 0 ≤ scale a ^ 3 * P.interaction a by positivity)
  have r := pow_le_pow_left₀ (mul_nonneg n.le (abs_nonneg _)) (change_bound s.1 z) 3
  rw [mul_pow] at r
  change scale a ^ 3 * (P.interaction a * |(1+change a z)^t - PowerTaylor.poly t (change a z)|) ≤ _
  linarith only [v,mul_le_mul_of_nonneg_left r (mul_nonneg p (PowerTaylor.third_nn t))]

theorem increment (z : Site) : Fast 1 (fun a => P.interaction (a+z) - P.interaction a) := by
  let t := -(P.s/2)
  refine (P.summable.mul_right (PowerTaylor.first t * price z)).of_norm_bounded_eventually ?_
  filter_upwards [small z] with a s
  have n := positive a
  have p := P.nonnegative a
  rw [Real.norm_eq_abs,pow_one,abs_of_nonneg
    (by positivity : 0 ≤ scale a * |P.interaction (a+z)-P.interaction a|),
    factor P s.1,← mul_sub_one,abs_mul,abs_of_nonneg p]
  have r := PowerTaylor.increment (t := t) (by unfold t; linarith [P.pos]) s.2
  have v := mul_le_mul_of_nonneg_left r (mul_nonneg n.le p)
  change scale a * (P.interaction a * |(1+change a z)^t - 1|) ≤ _
  linarith only [v,mul_le_mul_of_nonneg_left (change_bound s.1 z)
    (mul_nonneg p (PowerTaylor.first_nn t))]

end Dipolar.PowerDecay
