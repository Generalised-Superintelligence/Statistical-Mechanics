module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Cancellation at the endpoints of a one-dimensional frequency interval
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology Real
open scoped Classical
namespace Continuum.ChordPhase

/-- Subtracting a fixed reference field removes the linear term. -/
def phase (v x : ℝ) := sin (v * (x / (2*π))) - v * sin (x / (2*π))

def cost (v : ℝ) := 1 + |v| + v^2

def chord (t : ℝ) := log (1 + 1/t)

def sectionValue (v d t : ℝ) :=
  if d = 0 then phase v (chord t) else
  if t ≤ 1/d - 1/2 then phase v (chord t + chord (2/d - 1 - t)) else 0

def profile (v d : ℝ) := 2 * ∫ t in Ioi 0, sectionValue v d t

variable {v d t : ℝ}

theorem positive (v : ℝ) : 0 < cost v := by unfold cost; positivity

private theorem small (x : ℝ) : |x - sin x| ≤ 2*x^2 := by
  by_cases h : |x| ≤ 1
  · have a := mul_le_mul_of_nonneg_left h (sq_nonneg |x|)
    rw [sq_abs] at a
    refine (abs_sub_sin_le x).trans ?_
    rw [pow_succ,sq_abs]
    nlinarith
  · have a := mul_le_mul_of_nonneg_left (le_of_not_ge h) (abs_nonneg x)
    rw [← sq,sq_abs] at a
    exact (abs_sub _ _).trans (by linarith [abs_sin_le_abs (x:=x)])

private theorem unitScale (x : ℝ) : |x / (2*π)| ≤ |x| := by
  rw [abs_div,abs_of_pos (by positivity : 0 < 2*π)]
  exact div_le_self (abs_nonneg _) (by linarith [pi_gt_three])

theorem quadratic (v x : ℝ) : |phase v x| ≤ 2*cost v*x^2 := by
  let y := x/(2*π)
  have g : y^2 ≤ x^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (unitScale x) 2
  have r : phase v x = v*(y - sin y) - (v*y - sin (v*y)) := by unfold phase y; ring
  rw [r]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (small y) (abs_nonneg v)) (small (v*y))).trans ?_
  rw [mul_pow]
  unfold cost
  nlinarith only [sq_nonneg x, mul_le_mul_of_nonneg_left g (abs_nonneg v),
    mul_le_mul_of_nonneg_left g (sq_nonneg v)]

theorem increment (v x y : ℝ) :
    |phase v (x+y) - phase v x| ≤ 2* |v| * |y| := by
  let a := x/(2*π)
  let b := y/(2*π)
  have h : phase v (x+y) - phase v x =
      (sin (v*(a+b)) - sin (v*a)) - v*(sin (a+b)-sin a) := by
    unfold phase a b
    rw [add_div]
    ring
  rw [h]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add (abs_sin_sub_sin_le _ _) (mul_le_mul_of_nonneg_left
    (abs_sin_sub_sin_le _ _) (abs_nonneg _))).trans ?_
  rw [mul_add,add_sub_cancel_left,add_sub_cancel_left,abs_mul]
  linarith only [mul_le_mul_of_nonneg_left (show |b| ≤ |y| from unitScale y) (abs_nonneg v)]

theorem chord_bound (h : 0 < t) : |chord t| ≤ 1/t := by
  have p : 1 ≤ 1+1/t := by simp [h.le]
  rw [chord,abs_of_nonneg (log_nonneg p)]
  simpa using log_le_sub_one_of_pos (zero_lt_one.trans_le p)

theorem far (h : 0 < d) (w : d ≤ 1) (p : 0 < t) (j : t ≤ 1/d - 1/2) :
    |chord (2/d - 1 - t)| ≤ 1/t ∧ |chord (2/d - 1 - t)| ≤ 2*d := by
  have z : 2/d = 2*(1/d) := by ring
  have e : 1 ≤ 1/d := (le_div_iff₀ h).mpr (by simpa)
  have a : t ≤ 2/d-1-t := by linarith
  have b : 1/(2*d) ≤ 2/d-1-t := by rw [show 1/(2*d) = 1/d/2 by ring]; linarith
  have r := chord_bound (p.trans_le a)
  refine ⟨r.trans (one_div_le_one_div_of_le p a),r.trans ?_⟩
  simpa using one_div_le_one_div_of_le (by positivity) b

theorem bounded (v x : ℝ) : |phase v x| ≤ cost v := by
  unfold phase cost
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add (abs_sin_le_one _) (mul_le_mul_of_nonneg_left (abs_sin_le_one _)
    (abs_nonneg v))).trans (by nlinarith [sq_nonneg v])

theorem uniform (v d t : ℝ) : |sectionValue v d t| ≤ cost v := by
  unfold sectionValue
  split_ifs
  · exact bounded _ _
  · exact bounded _ _
  · simpa using (positive v).le

theorem decay (v d : ℝ) (p : 0 < t) :
    |sectionValue v d t| ≤ 8 * cost v * (t^2)⁻¹ := by
  have j (x : ℝ) (g : |x| ≤ 2*(1/t)) :
      |phase v x| ≤ 8 * cost v * (t^2)⁻¹ := by
    refine (quadratic v x).trans ?_
    have u := pow_le_pow_left₀ (abs_nonneg _) g 2
    rw [sq_abs,mul_pow,div_pow,one_pow,one_div] at u
    have := positive v
    nlinarith only [mul_le_mul_of_nonneg_left u this.le]
  have c := chord_bound p
  unfold sectionValue
  split_ifs with e h
  · exact j _ (by linarith [abs_nonneg (chord t)])
  · have r : t ≤ 2/d-1-t := by linarith [show 2/d = 2*(1/d) by ring]
    have k := (chord_bound (p.trans_le r)).trans (one_div_le_one_div_of_le p r)
    exact j _ ((abs_add_le _ _).trans (by linarith))
  · rw [abs_zero]
    have := positive v
    positivity

theorem near (v : ℝ) (h : 0 < d) (p : 0 < t) :
    |sectionValue v d t - sectionValue v 0 t| ≤ 4 * cost v * d := by
  have l : |v| ≤ cost v := by unfold cost; nlinarith [sq_nonneg v]
  have a := positive v
  by_cases w : d ≤ 1
  · simp only [sectionValue,ite_eq_right h.ne',ite_true]
    split_ifs with j
    · refine (increment _ _ _).trans ?_
      have i := (far h w p j).2
      nlinarith only [mul_le_mul_of_nonneg_left i (abs_nonneg v),
        mul_le_mul_of_nonneg_right l h.le]
    · rw [zero_sub,abs_neg]
      have z : 1/(2*d) ≤ t := by
        rw [show 1/(2*d) = 1/d/2 by ring]
        linarith [show 1 ≤ 1/d from (le_div_iff₀ h).mpr (by simpa)]
      have b : |chord t| ≤ 2*d :=
        (chord_bound p).trans (by simpa using one_div_le_one_div_of_le (by positivity) z)
      have o := increment v 0 (chord t)
      rw [zero_add,show phase v 0 = 0 by simp [phase],sub_zero] at o
      nlinarith only [o,mul_le_mul_of_nonneg_left b (abs_nonneg v),
        mul_le_mul_of_nonneg_right l h.le]
  · refine (abs_sub _ _).trans ((add_le_add (uniform v d t) (uniform v 0 t)).trans ?_)
    nlinarith

theorem measurable (v : ℝ) : Measurable (Function.uncurry (sectionValue v)) := by
  unfold Function.uncurry sectionValue
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) ?_
    (Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) ?_ measurable_const)
  all_goals unfold phase chord; fun_prop

theorem profile_measurable (v : ℝ) : Measurable (profile v) :=
  measurable_const.mul (measurable v).stronglyMeasurable.integral_prod_right'.measurable

end Continuum.ChordPhase
