module

public import Dipolar.JumpCurve

/-!
# Differentiating the two polynomial approximants
-/

@[expose] public section
noncomputable section
open Dipolar.JumpCurve Dipolar.TaylorControl Dipolar.WideProfile
open Dipolar.WideEnclosure (A)

namespace Dipolar.ProfileCurve

def F1 (s : ℝ) := Reciprocal.eval [-129123,294642,-246849,140472] s / 100000
def F2 (s : ℝ) := Reciprocal.eval [294642,-493698,421416] s / 100000
def B1 (s : ℝ) :=
  Reciprocal.eval [42999,-2706,148662,-292536,834045,-899034,454517] s / 100000
def B2 (s : ℝ) := Reciprocal.eval [-2706,297324,-877608,3336180,-4495170,2727102] s / 100000

def low : Curve := ⟨A,fun s => -4/s^3 - F1 s,fun s => 12/s^4 - F2 s⟩
def high : Curve := ⟨B,B1,B2⟩

def diff : List ℤ → ℝ → ℝ
  | [], _ => 0
  | _::l, s => Reciprocal.eval l s + s*diff l s

theorem gradient (l : List ℤ) (s : ℝ) :
    HasDerivAt (Reciprocal.eval l) (diff l s) s := by
  induction l with
  | nil => exact hasDerivAt_const s 0
  | cons z l ih =>
    have d := ((hasDerivAt_id' s).mul ih).const_add (z:ℝ)
    rw [one_mul] at d
    exact d

theorem jetF (s : ℝ) : Jet F F1 F2 s := by
  constructor
  · convert (gradient f s).div_const 100000 using 1
    · rfl
    · norm_num [F1,f,Reciprocal.eval,diff];ring
  · convert (gradient [-129123,294642,-246849,140472] s).div_const 100000 using 1
    · rfl
    · norm_num [F2,Reciprocal.eval,diff];ring

theorem jetB (s : ℝ) : Smooth high s := by
  constructor
  · convert (gradient b s).div_const 100000 using 1
    · rfl
    · norm_num [high,B1,b,Reciprocal.eval,diff];ring
  · convert (gradient [42999,-2706,148662,-292536,834045,-899034,454517] s).div_const 100000 using 1
    · rfl
    · norm_num [high,B2,Reciprocal.eval,diff];ring

theorem jetA {s : ℝ} (j : 0 < s) : Smooth low s := by
  have t : Jet (fun x => 2/x^2) (fun x => -4/x^3) (fun x => 12/x^4) s := by
    constructor
    · convert (hasDerivAt_const s (2:ℝ)).div
        ((hasDerivAt_id' s).fun_pow 2) (by positivity) using 1
      norm_num only [Nat.cast_ofNat]
      field_simp;ring
    · convert (hasDerivAt_const s (-4:ℝ)).div
        ((hasDerivAt_id' s).fun_pow 3) (by positivity) using 1
      norm_num only [Nat.cast_ofNat]
      field_simp;ring
  exact t.sub (jetF s)

end Dipolar.ProfileCurve
