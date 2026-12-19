module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Uniform second-order expansion for real inverse powers
-/

@[expose] public section
noncomputable section
open Set
namespace Dipolar.PowerTaylor

def poly (t x : ℝ) := 1 + t*x + t*(t-1)/2*x^2
def first (t : ℝ) := |t| * (1/2:ℝ)^(t-1)
def second (t : ℝ) := |t| * first (t-1)
def third (t : ℝ) := |t| * second (t-1)

theorem first_nn (t : ℝ) : 0 ≤ first t := by unfold first; positivity
theorem second_nn (t : ℝ) : 0 ≤ second t := mul_nonneg (abs_nonneg _) (first_nn _)
theorem third_nn (t : ℝ) : 0 ≤ third t := mul_nonneg (abs_nonneg _) (second_nn _)

private theorem line {f g : ℝ → ℝ} {x C : ℝ} (h : |x| ≤ 1/2)
    (d : ∀ y, 0 < 1+y → HasDerivAt f (g y) y)
    (p : ∀ y, |y| ≤ |x| → |g y| ≤ C) : |f x - f 0| ≤ C * |x| := by
  have z : (0:ℝ) ∈ Icc (-|x|) |x| := abs_le.mp (by simp)
  have r := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := g)
    (fun y v => (d y (by have a := (mem_Icc.mp v).1; linarith)).hasDerivWithinAt)
    (fun y v => by rw [Real.norm_eq_abs]; exact p y (abs_le.mpr v))
    (convex_Icc _ _) z (abs_le.mp (le_refl |x|))
  simpa only [Real.norm_eq_abs,sub_zero] using r

private theorem power (t y : ℝ) (p : 0 < 1+y) :
    HasDerivAt (fun x : ℝ => (1+x)^t) (t*(1+y)^(t-1)) y := by
  simpa only [one_mul] using
    (((hasDerivAt_id' y).const_add 1).rpow_const (p := t) (Or.inl p.ne'))

theorem increment {t x : ℝ} (v : t ≤ 0) (h : |x| ≤ 1/2) :
    |(1+x)^t - 1| ≤ first t * |x| := by
  have a := line h (power t) (C := first t) (by
    intro y z
    have q : 1/2 ≤ 1+y := by linarith [(abs_le.mp z).1]
    rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < 1+y) _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by norm_num) q (by linarith)) (abs_nonneg _))
  simpa using a

theorem linear {t x : ℝ} (v : t ≤ 0) (h : |x| ≤ 1/2) :
    |(1+x)^t - (1+t*x)| ≤ second t * |x|^2 := by
  let f (y : ℝ) := (1+y)^t - (1+t*y)
  have d (y : ℝ) (p : 0 < 1+y) : HasDerivAt f (t*((1+y)^(t-1)-1)) y := by
    rw [mul_sub,mul_one]
    simpa only [f,Pi.sub_def,mul_one] using (power t y p).sub (((hasDerivAt_id' y).const_mul t).const_add 1)
  have a := line h d (C := second t * |x|) (by
    intro y z
    rw [abs_mul,second,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((increment (t := t-1) (by linarith) (z.trans h)).trans
        (mul_le_mul_of_nonneg_left z (first_nn _))) (abs_nonneg _))
  simpa [f,sq,mul_assoc] using a

theorem quadratic {t x : ℝ} (v : t ≤ 0) (h : |x| ≤ 1/2) :
    |(1+x)^t - poly t x| ≤ third t * |x|^3 := by
  let f (y : ℝ) := (1+y)^t - poly t y
  have d (y : ℝ) (p : 0 < 1+y) : HasDerivAt f (t*((1+y)^(t-1)-(1+(t-1)*y))) y := by
    have k := (power t y p).sub ((((hasDerivAt_id' y).const_mul t).const_add 1).add
      (((hasDerivAt_id' y).mul (hasDerivAt_id' y)).const_mul (t*(t-1)/2)))
    simp only [f,poly,pow_two]
    convert k using 1
    ring
  have a := line h d (C := third t * |x|^2) (by
    intro y z
    rw [abs_mul,third,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((linear (t := t-1) (by linarith) (z.trans h)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) z _) (second_nn _)))
      (abs_nonneg _))
  simpa [f,poly,pow_succ _ 2,mul_assoc] using a

end Dipolar.PowerTaylor
