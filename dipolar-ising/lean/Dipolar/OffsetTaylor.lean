module

public import Dipolar.OffsetDerivative

/-!
# Taylor expansion in the splitting offset

The mixed product has a small second derivative even at a frequency
axis. The estimate retains both powers of each frequency there.
-/

@[expose] public section
noncomputable section
open Set Dipolar.JumpCurve Dipolar.Frequency Dipolar.WindowProfile
open Dipolar.Majorants Dipolar.OffsetDerivative
open Dipolar.WideProfile (B)

namespace Dipolar.OffsetTaylor

def movingA (x s : ℝ) := swing x (-1) (a s)
def movingB (x s : ℝ) := swing x 1 (b s)
def fixed (x s : ℝ) := swing x 0 (fun _ => n s)

def shift (q : Zone) (x y s : ℝ) : Curve :=
  match q with
  | .near => (((movingA x s).mul (fixed y s)).add
      ((fixed x s).mul (movingA y s))).add ((movingB x s).mul (movingB y s))
  | .side => (((movingA y s).add (movingB y s)).add (fixed y s)).smul 2
  | .high => const 8

def charge (q : Zone) (x y s : ℝ) := (shift q x y s).smul (B s)
def limit : Zone → ℝ
  | .near => 3
  | .side => 1/20
  | .high => 0

variable {x y s d : ℝ} {q : Zone}

theorem amount (q : Zone) (x y s d : ℝ) :
    (charge q x y s).fn d = price q x y s d := by cases q <;> rfl

theorem slope (q : Zone) (x y s : ℝ) :
    (charge q x y s).d 0 = (G q x y).fn s := by
  cases q <;> simp [charge,shift,G,rate,early,late,Curve.mul,Curve.add,Curve.sub,Curve.smul,
    movingA,movingB,fixed,swing,tangent,BillCurve.full,BillCurve.large,ProfileCurve.high,
    const] <;> ring <;> simp

theorem positive (p : s ∈ Icc (0:ℝ) 1) : 0 ≤ B s :=
  le_trans (abs_nonneg _) (RadialCurve.upper p).value

theorem curve (u : Inside q x y) (p : s ∈ Icc (0:ℝ) 1) (e : |d| ≤ 1/64) :
    Smooth (charge q x y s) d ∧ |(charge q x y s).dd d| ≤ limit q*area x y := by
  obtain ⟨l,r,k,_⟩ := lengths p e
  have da : HasDerivAt (a s) (-1) d := (hasDerivAt_id' d).const_sub _
  have db : HasDerivAt (b s) 1 d := (hasDerivAt_id' d).const_add _
  have i (z : ℝ) := oscillation z da (by norm_num : |(-1:ℝ)| ≤ 1) l
  have j (z : ℝ) := oscillation z db (by norm_num : |(1:ℝ)| ≤ 1) r
  have f (z : ℝ) := oscillation z (hasDerivAt_const d (n s)) (by norm_num : |(0:ℝ)| ≤ 0)
    (by linarith only [k])
  have t := positive p
  have w := (abs_of_nonneg t).le
  cases q with
  | near =>
    have m := ((((i x).mul (f y)).add ((f x).mul (i y))).add ((j x).mul (j y))).smul _ w
    refine ⟨m.smooth,m.second.trans ?_⟩
    have v : b s d ≤ b s (1/64) := add_le_add (le_refl _) (le_of_abs_le e)
    have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r v 2) t
    have h : B s * ((n s)^2 + 3*(b s d)^2) ≤ 3 := by linarith only [z,shift_curve p.1 p.2]
    unfold limit
    dsimp only
    unfold area
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ x^2*y^2 by positivity)]
  | side =>
    have m := ((((i y).add (j y)).add (f y)).smul 2 (by norm_num : |(2:ℝ)| ≤ 2)).smul _ w
    refine ⟨m.smooth,m.second.trans ?_⟩
    have z : 1 ≤ (n s)^2 := by nlinarith only [k]
    have h : B s ≤ 101/100 := by
      have l := mul_le_mul_of_nonneg_left z t
      linarith only [l,weighted_length p.1 p.2,mul_nonneg p.1 (sq_nonneg (n s))]
    rw [limit]
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg y),u.side,sq_nonneg y]
  | high =>
    refine ⟨(constant d 8 (by norm_num)).smooth.smul _,?_⟩
    simp [charge,shift,Curve.smul,const,limit]

theorem remainder (u : Inside q x y) (p : s ∈ Icc (0:ℝ) 1) (e : |d| ≤ 1/64) :
    |price q x y s d - price q x y s 0 - (G q x y).fn s*d| ≤
      limit q * area x y / 2 * d^2 := by
  have z (t : ℝ) (h : t ∈ Icc (-(1/64:ℝ)) (1/64)) :=
    curve u p (abs_le.mpr h)
  simpa only [amount,slope,sub_zero] using TaylorControl.quadratic (convex_Icc _ _)
    (fun t h => (z t h).1) (fun t h => (z t h).2)
    (show (0:ℝ) ∈ Icc (- (1/64:ℝ)) (1/64) by norm_num) (abs_le.mp e)

end Dipolar.OffsetTaylor
