module

public import Thermal.CountedLevels
public import Thermal.Arrhenius

/-!
# Error estimates after cancellation

If the retained sum starts at A and the relative error has
exponent a, its absolute error can be rescaled at any energy
strictly below A+a and below the omitted spectrum.
-/

@[expose] public section
noncomputable section
open Real Filter Topology Thermal.FirstLevel Thermal.FillingCode
namespace Thermal.ExponentialTransfer

variable {a b A B Y r p β R N d K α τ : ℝ} {m : ℕ}

theorem absorb (u : a < b) (x y : ℝ) :
    ∀ᶠ β : ℝ in atTop, (x+β*y)*exp (-(β*b)) ≤ exp (-(β*a)) := by
  have h := sub_pos.mpr u
  have f : Tendsto (fun β : ℝ => β*(b-a)) atTop atTop :=
    tendsto_id.atTop_mul_const h
  have t : Tendsto (fun β => (x+β*y)*exp (-(β*(b-a)))) atTop (𝓝 0) := by
    have q := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp f
    have v := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp f)
    have w := (v.const_mul x).add (q.const_mul (y/(b-a)))
    rw [mul_zero,mul_zero,add_zero] at w
    refine w.congr' (Eventually.of_forall fun β => ?_)
    simp only [Function.comp_apply,pow_one]
    field_simp
  filter_upwards [t.eventually (gt_mem_nhds zero_lt_one)] with β e
  rw [show -(β*b) = -(β*(b-a)) + -(β*a) by ring,exp_add,← mul_assoc]
  exact mul_le_of_le_one_left (exp_pos _).le e.le

theorem constant (u : a < b) (x : ℝ) :
    ∀ᶠ β : ℝ in atTop, x*exp (-(β*b)) ≤ exp (-(β*a)) := by
  simpa using absorb u x 0

theorem frequency (u : a < b) (m : ℕ) (K α : ℝ) :
    ∀ᶠ β : ℝ in atTop, ∀ τ : ℝ, β*b ≤ m*(τ/2) → budget K (τ/2) ≤ 1 →
      FrequencyGain.total m K α τ (-(β*b)+1) ≤ exp (-(β*a)) := by
  filter_upwards [constant u (exp 1 * 64^m * multiplicity m K α + 1)] with β t
  intro τ l e
  unfold FrequencyGain.total
  rw [exp_add]
  have g := (mul_le_of_le_one_right (exp_pos (-(m*(τ/2)))).le e).trans
    (exp_le_exp.mpr (neg_le_neg l))
  linarith only [t,g]

theorem transfer (z : 0 ≤ β) (t : 0 ≤ R) (w : R ≤ N*exp (-(β*A))) (n : 0 ≤ N)
    (l : B+r ≤ A+a) (o : B+r ≤ Y)
    (h : 0 ≤ d) (k : d ≤ 1) (v : d ≤ exp (-(β*a)))
    (u : exp (-d)*R ≤ p) (g : p ≤ exp d*R + error m K α τ (-(β*Y)) d)
    (e : budget K (τ/2) ≤ 1) (q : β*(B+r) ≤ m*(τ/2)) (j : 0 ≤ multiplicity m K α) :
    |exp (β*B)*(p-R)| ≤ Arrhenius.cost N (multiplicity m K α) * exp (-(β*r)) := by
  have b := abs_exp_sub_one_le (show |d| ≤ 1 by rwa [abs_of_nonneg h])
  rw [abs_of_nonneg h] at b
  have i : exp (β*B)*(d*R) ≤ N*exp (-(β*r)) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul v w t (exp_pos _).le) (exp_pos (β*B)).le).trans ?_
    rw [show exp (β*B)*(exp (-(β*a))*(N*exp (-(β*A)))) =
      N*(exp (β*B)*exp (-(β*a))*exp (-(β*A))) by ring,← exp_add,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_left l z])) n
  have f := Arrhenius.residual z (γ := Y-B) (by linarith only [o]) q k e j
  rw [add_sub_cancel] at f
  unfold Arrhenius.cost
  rw [abs_le]
  constructor
  · have a : -(d*R) ≤ p-R := by
      linarith only [u,mul_le_mul_of_nonneg_right (add_one_le_exp (-d)) t]
    linarith only [mul_le_mul_of_nonneg_left a (exp_pos (β*B)).le,i,
      mul_nonneg n (exp_pos (-(β*r))).le,mul_nonneg j (exp_pos (-(β*r))).le,exp_pos (-(β*r))]
  have a : p-R ≤ 2*(d*R) + error m K α τ (-(β*Y)) d := by
    linarith only [g,mul_le_mul_of_nonneg_right (abs_le.mp b).2 t]
  linarith only [mul_le_mul_of_nonneg_left a (exp_pos (β*B)).le,i,f]

end Thermal.ExponentialTransfer
