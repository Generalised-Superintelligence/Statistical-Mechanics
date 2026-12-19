module

public import Dipolar.WideScale
public import Dipolar.LogMoment

/-!
# A common moment transform at scale h + 1/2

Multiplication by a polynomial in exp(−mt) shifts the power in the
central Laplace transform. All shifts are taken before the interval
bounds, preserving the cancellation in long jumps near the endpoint.
-/

@[expose] public section
noncomputable section
open Real Dipolar.ZeroMode Dipolar.TailMoments Dipolar.WideScale

namespace Dipolar.ScaledMoment

def Has (m : ℝ) (f : ℝ → ℝ) (a : ℝ) := HasMoment f (a/m^2)
def T (m y r : ℝ) := exp ((m*y-1)*log r)
def base (m r : ℝ) := exp (m*log r)
def V (m y r : ℝ) := T m y r * P (base m r)

def tr : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a::l, y => (a:ℝ) * (2 * (y^2)⁻¹) + tr l (y+1)

def W := tr coeff

variable {m y a b : ℝ} {f g : ℝ → ℝ}

theorem Has.add (p : Has m f a) (q : Has m g b) : Has m (fun r => f r + g r) (a+b) := by
  rw [Has,add_div]
  exact HasMoment.add p q

theorem Has.smul (p : Has m f a) (c : ℝ) : Has m (fun r => c*f r) (c*a) := by
  rw [Has,mul_div_assoc]
  exact HasMoment.smul p c

theorem Has.sub (p : Has m f a) (q : Has m g b) : Has m (fun r => f r - g r) (a-b) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using p.add (q.smul (-1))

theorem single (p : 2 ≤ m*y) : Has m (T m y) (2 * (y^2)⁻¹) := by
  have a := (LogMoment.value 0 p).smul (1/2)
  have e : (fun r => 1/2*LogMoment.point (m*y) 0 r) = T m y := by
    ext r
    simp only [LogMoment.point,T,neg_mul_neg,pow_zero,mul_one,Nat.factorial_zero,
      Nat.cast_one,div_one]
    ring
  rw [e] at a
  rw [Has]
  convert a using 1
  norm_num
  rw [mul_pow]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem transform (p : 2 ≤ m) (q : 1 ≤ y) (l : List ℤ) :
    Has m (fun r => T m y r * Reciprocal.eval l (base m r)) (tr l y) := by
  induction l generalizing y with
  | nil =>
    rw [tr,Has,zero_div]
    simpa only [Reciprocal.eval,mul_zero] using
      (show HasMoment (fun _ => 0) 0 by simpa using ZeroMode.constant 0)
  | cons a l ih =>
    have e : (fun r => T m y r * Reciprocal.eval (a::l) (base m r)) =
        fun r => a*T m y r + T m (y+1) r * Reciprocal.eval l (base m r) := by
      ext r
      have i : T m (y+1) r = T m y r * base m r := by
        rw [T,T,base,← exp_add]
        congr 1
        ring
      rw [i,Reciprocal.eval]
      ring
    rw [e,tr]
    exact ((single (m:=m) (y:=y) (by nlinarith)).smul a).add (ih (by linarith))

theorem value (p : 2 ≤ m) (q : 1 ≤ y) : Has m (V m y) (W y) :=
  transform p q coeff

end Dipolar.ScaledMoment
