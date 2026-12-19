module

public import Continuum.IntervalResponse

/-!
# Uniform field estimates for the centered interval response
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Classical
open Continuum.RealResolvent (price)
open Continuum.RemoteInterval (referenceShift budget cost)
namespace Continuum.TiltBound

def tilt (v : ℝ) := Real.exp v - 1

def size (v : ℝ) := price (tilt v)

theorem domain (v : ℝ) : -1 < tilt v := by unfold tilt; linarith [Real.exp_pos v]

theorem recover (v : ℝ) : Real.log (1 + tilt v) = v := by
  simp [tilt]

theorem one (v : ℝ) : 1 ≤ size v := LogResolvent.unit (domain v)

theorem positive (v : ℝ) : 0 < size v := zero_lt_one.trans_le (one v)

theorem tilt_bound (v : ℝ) : |tilt v| ≤ size v := by
  have h := domain v
  unfold size price
  linarith [inv_pos.mpr (show 0 < 1+tilt v by linarith)]

theorem field_bound (v : ℝ) : |v| ≤ |tilt v| * size v := by
  have a := domain v
  have p : 0 < 1 + tilt v := by linarith
  have h := Real.log_le_sub_one_of_pos p
  have k := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [recover] at h
  rw [Real.log_inv,recover] at k
  refine abs_le.mpr ⟨?_,?_⟩
  · have b : (1+tilt v)⁻¹ ≤ size v := by
      unfold size price
      linarith [abs_nonneg (tilt v)]
    have e : (1+tilt v)⁻¹ - 1 = -tilt v * (1+tilt v)⁻¹ := by field_simp; ring
    rw [e] at k
    linarith [mul_le_mul (neg_le_abs (tilt v)) b (inv_pos.mpr p).le (abs_nonneg _)]
  · linarith [le_abs_self (tilt v),mul_le_mul_of_nonneg_left (one v) (abs_nonneg (tilt v))]

theorem cost_nonneg (v u : ℝ) : 0 ≤ cost (tilt v) u := by
  have p : 0 < price (tilt v) := positive v
  unfold cost
  positivity

theorem budget_bound (v u : ℝ) (j : u = 0 ∨ u = 1) :
    budget (tilt v) u ≤ (1 + cost referenceShift u) * (|tilt v| * size v ^ 7) := by
  have p := positive v
  have a := domain v
  have l : |1+u*tilt v| ≤ size v := by
    rcases j with rfl|rfl
    · simpa using one v
    · rw [one_mul,abs_of_pos (by linarith : 0 < 1 + tilt v)]
      unfold size price
      linarith [le_abs_self (tilt v),inv_pos.mpr (show 0 < 1+tilt v by linarith)]
  have b : cost (tilt v) u ≤ |tilt v| * size v ^ 7 := by
    unfold cost
    rw [show (5+1:ℝ) = (6:ℕ) by norm_num,Real.rpow_natCast]
    change |1+u*tilt v| * |tilt v| * size v ^ 6 ≤ _
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l (abs_nonneg _))
      (by positivity : 0 ≤ size v ^ 6)).trans_eq ?_
    ring
  have w := (field_bound v).trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (one v) (show (7:ℕ) ≠ 0 by decide)) (abs_nonneg _))
  rw [budget,recover,add_mul,one_mul,mul_comm (cost referenceShift u)]
  exact add_le_add b (mul_le_mul_of_nonneg_right w (cost_nonneg 1 u))

/-- Subtraction at field one must also account for the change of
resolvent denominator. Reflection exchanges the two observations at
opposite fields and determines the extra term from field minus one. -/
def pair (W V : ℝ → ℂ) (v : ℝ) :=
  V v + ((tilt v : ℂ)⁻¹) * (V v - W v)

def error (J W : ℝ → ℂ) (v : ℝ) :=
  J v - (v:ℂ) * J 1 - 2 * (W v - (v:ℂ) * W 1)

def factor (v : ℝ) := v * ((tilt v)⁻¹ - (tilt 1)⁻¹) / 2

theorem identity (J W V : ℝ → ℂ) (a : W (-1) = - V 1) (b : V (-1) = - W 1)
    (v : ℝ) :
    error J (pair W V) v = error J V v +
      (tilt v : ℂ)⁻¹ * (error J V v - error J W v) +
      (factor v : ℂ) * (error J V (-1) - error J W (-1)) := by
  simp only [error,pair,factor,a,b,Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_div,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_ofNat]
  ring

theorem divide_bound (v : ℝ) : |(tilt v)⁻¹| * |tilt v| ≤ 1 := by
  rw [← abs_mul]
  by_cases p : tilt v = 0
  · simp [p]
  · simp [p]

def fee := 1 + |(tilt 1)⁻¹|

theorem factor_bound (v : ℝ) : |factor v| ≤ fee * size v ^ 8 := by
  have a := positive v
  have p : size v ≤ size v ^ 8 := le_self_pow₀ (one v) (by decide)
  have h : |v| ≤ size v ^ 8 := by
    refine (field_bound v).trans ?_
    refine (mul_le_mul_of_nonneg_right (tilt_bound v) a.le).trans ?_
    rw [← sq]
    exact pow_le_pow_right₀ (one v) (by decide)
  have b : |v| * |(tilt v)⁻¹| ≤ size v ^ 8 := by
    refine (mul_le_mul_of_nonneg_right (field_bound v) (abs_nonneg _)).trans ?_
    rw [mul_comm,← mul_assoc]
    exact (mul_le_of_le_one_left a.le (divide_bound v)).trans p
  rw [factor,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans ?_
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg v)).trans ?_
  rw [mul_add,fee,add_mul,one_mul,mul_comm |(tilt 1)⁻¹|]
  exact add_le_add b (mul_le_mul_of_nonneg_right h (abs_nonneg _))

def penalty (v : ℝ) :=
  4 * budget (tilt v) 0 + 2 * budget (tilt v) 1

def multiplier :=
  4 * (1 + cost referenceShift 0) + 2 * (1 + cost referenceShift 1)

theorem multiplier_pos : 0 < multiplier := by
  unfold multiplier
  linarith [show 0 ≤ cost referenceShift 0 from cost_nonneg 1 0,
    show 0 ≤ cost referenceShift 1 from cost_nonneg 1 1]

theorem penalty_bound (v : ℝ) : penalty v ≤ multiplier * (|tilt v| * size v ^ 7) := by
  unfold penalty multiplier
  linarith only [budget_bound v 0 (Or.inl rfl),budget_bound v 1 (Or.inr rfl)]

theorem penalty_pos (v : ℝ) : 0 ≤ penalty v := by
  have l (u : ℝ) : 0 ≤ budget (tilt v) u := add_nonneg (cost_nonneg v u)
    (mul_nonneg (abs_nonneg _) (cost_nonneg 1 u))
  exact add_nonneg (mul_nonneg (by norm_num) (l 0)) (mul_nonneg (by norm_num) (l 1))

def charge := 2 * multiplier + fee * penalty (-1)

theorem charge_pos : 0 < charge := by
  have a := multiplier_pos
  have b := penalty_pos (-1)
  unfold charge fee
  positivity

theorem combine (J W V : ℝ → ℂ) (a : W (-1) = - V 1) (b : V (-1) = - W 1)
    {A : ℝ} (p : 0 ≤ A)
    (h : ∀ v, ‖error J W v‖ ≤ 2*A*budget (tilt v) 1)
    (g : ∀ v, ‖error J V v‖ ≤ 4*A*budget (tilt v) 0) (v : ℝ) :
    ‖error J (pair W V) v‖ ≤ charge * A * size v ^ 8 := by
  have l := positive v
  have c := multiplier_pos
  have k (s : ℝ) : ‖error J V s - error J W s‖ ≤ A * penalty s := by
    refine (norm_sub_le _ _).trans ?_
    unfold penalty
    linarith only [h s,g s]
  have n : ‖error J V v‖ ≤ multiplier * A * size v ^ 8 := by
    have q : ‖error J V v‖ ≤ A * penalty v := by
      unfold penalty
      linarith [g v,h v,norm_nonneg (error J W v)]
    refine q.trans ((mul_le_mul_of_nonneg_left (penalty_bound v) p).trans ?_)
    rw [← mul_assoc,mul_comm A,pow_succ (size v) 7,mul_comm |tilt v|]
    gcongr
    exact tilt_bound v
  have m : |(tilt v)⁻¹| * ‖error J V v - error J W v‖ ≤ multiplier * A * size v ^ 8 := by
    refine (mul_le_mul_of_nonneg_left ((k v).trans (mul_le_mul_of_nonneg_left
      (penalty_bound v) p)) (abs_nonneg _)).trans ?_
    calc
      _ = multiplier*A*((|(tilt v)⁻¹| * |tilt v|)*size v ^ 7) := by ring
      _ ≤ multiplier*A*(1*size v ^ 8) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul (divide_bound v)
          (pow_le_pow_right₀ (one v) (by decide)) (by positivity) zero_le_one) (by positivity)
      _ = _ := by ring
  rw [identity J W V a b]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul,norm_mul,norm_inv,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,← abs_inv]
  refine (add_le_add (add_le_add n m) (mul_le_mul (factor_bound v) (k (-1))
    (norm_nonneg _) (by unfold fee; positivity))).trans_eq ?_
  unfold charge
  ring

end Continuum.TiltBound
