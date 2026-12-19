module

public import Thermal.FirstLevel

/-!
# Recovering the leading coefficient

The logarithmic error on the isolated activity and the gap to the
remaining activities may have unrelated exponential rates.
-/

@[expose] public section
noncomputable section
open Real Thermal.FirstLevel Thermal.FillingCode
namespace Thermal.Arrhenius

variable {β A a p b ρ d α K τ γ : ℝ} {m : ℕ}

def cost (ρ C : ℝ) := 2*ρ + 3*(C+1)

theorem scale (h : 0 ≤ ρ) (f : 0 ≤ d) (k : d ≤ 1)
    (v : d ≤ exp (-(β*a))) (x : p - ρ * exp (-(β*A)+d) ≤ b)
    (y : ρ * exp (-(β*A)-d) ≤ p) {C : ℝ} (j : 0 ≤ C)
    (q : exp (β*A)*b ≤ 3*(C+1)*exp (-(β*a))) :
    |exp (β*A)*p-ρ| ≤ cost ρ C * exp (-(β*a)) := by
  have t := abs_exp_sub_one_le (show |d| ≤ 1 by rwa [abs_of_nonneg f])
  rw [abs_of_nonneg f] at t
  have l : exp (β*A) * (ρ*exp (-(β*A)-d)) = ρ*exp (-d) := by
    rw [mul_left_comm,← exp_add,show β*A+(-(β*A)-d) = -d by ring]
  have r : exp (β*A) * (ρ*exp (-(β*A)+d)) = ρ*exp d := by
    rw [mul_left_comm,← exp_add,show β*A+(-(β*A)+d) = d by ring]
  have g := mul_le_mul_of_nonneg_left x (exp_pos (β*A)).le
  have u := mul_le_mul_of_nonneg_left y (exp_pos (β*A)).le
  rw [mul_sub,r] at g
  rw [l] at u
  have z := mul_le_mul_of_nonneg_left v h
  unfold cost
  rw [abs_le]
  constructor
  · have a₁ := mul_le_mul_of_nonneg_left (add_one_le_exp (-d)) h
    linarith only [u,a₁,z,mul_nonneg h (exp_pos (-(β*a))).le,
      mul_nonneg j (exp_pos (-(β*a))).le,exp_pos (-(β*a))]
  linarith only [g,mul_le_mul_of_nonneg_left (abs_le.mp t).2 h,z,q]

theorem residual (p : 0 ≤ β) (j : a ≤ γ) (r : β*(A+a) ≤ m*(τ/2))
    (k : d ≤ 1) (e : budget K (τ/2) ≤ 1)
    (y : 0 ≤ multiplicity m K α) :
    exp (β*A) * error m K α τ (-(β*(A+γ))) d ≤
      3*(multiplicity m K α+1)*exp (-(β*a)) := by
  have h : exp d ≤ 3 := (exp_le_exp.mpr k).trans (by
    have t := abs_exp_sub_one_le (x := 1) (by norm_num)
    rw [abs_one] at t
    linarith only [(abs_le.mp t).2])
  have u : exp (-(β*(A+γ))) ≤ exp (-(β*(A+a))) :=
    exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (add_le_add le_rfl j) p))
  have l := (mul_le_of_le_one_right (exp_pos (-(m*(τ/2)))).le e).trans (exp_le_exp.mpr (neg_le_neg r))
  unfold error
  have w := add_le_add (mul_le_mul_of_nonneg_right u y) l
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w (exp_pos d).le)
    (exp_pos (β*A)).le).trans ?_
  have q : exp (β*A)*exp (-(β*(A+a))) = exp (-(β*a)) := by
    rw [← exp_add]; congr 1; ring
  rw [← q]
  have z : 0 ≤ multiplicity m K α + 1 := by positivity
  have i := mul_le_mul_of_nonneg_right h
    (mul_nonneg z (mul_nonneg (exp_pos (β*A)).le (exp_pos (-(β*(A+a)))).le))
  linarith only [i]

end Thermal.Arrhenius
