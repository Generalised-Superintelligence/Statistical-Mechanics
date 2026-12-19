module

public import Dipolar.RadialCurve

/-!
# Variation of the triangle charge along the jump mesh

The offset is fixed between zero and 1/256. This covers both reference
sums used to price the mean rounding error.
-/

@[expose] public section
noncomputable section
open Set Dipolar.JumpCurve Dipolar.Frequency Dipolar.WindowProfile
open Dipolar.Majorants

namespace Dipolar.BillCurve

def small (x d : ℝ) := swing x (-3/4) (fun t => a t d)
def large (x d : ℝ) := swing x (-1/4) (fun t => b t d)
def full (x : ℝ) := swing x (-1) n

def bill (q : Zone) (x y d : ℝ) : Curve :=
  match q with
  | .near => (((small x d).mul (full y)).add ((full x).mul (small y d))).add
      ((large x d).mul (large y d))
  | .side => (((small y d).add (large y d)).add (full y)).smul 2
  | .high => const 8

variable {d s x y : ℝ}

theorem da (s d : ℝ) : HasDerivAt (fun t => a t d) (-3/4) s := by
  convert (((hasDerivAt_id' s).const_mul (3/4)).const_sub 1).sub_const d using 1
  · rfl
  · ring

theorem db (s d : ℝ) : HasDerivAt (fun t => b t d) (-1/4) s := by
  convert (((hasDerivAt_id' s).const_mul (1/4)).const_sub 1).add_const d using 1
  · rfl
  · ring

theorem first (p : s ∈ Icc (0:ℝ) 1) (w : d ∈ Icc (0:ℝ) (1/256)) (x : ℝ) :
    Bound (small x d) s ((a s 0)^2/2*x^2) (3/4*(a s 0*x^2)) ((3/4)^2*x^2) := by
  have l : 0 ≤ a s d := by unfold a;linarith only [p.2,w.2]
  have i : a s d ≤ a s 0 := by unfold a;linarith only [w.1]
  have e := oscillation x (da s d) (by norm_num : |(-3/4:ℝ)| ≤ 3/4) l
  exact ⟨e.smooth,e.value.trans (by gcongr),e.first.trans (by gcongr),e.second⟩

theorem next (p : s ∈ Icc (0:ℝ) 1) (w : d ∈ Icc (0:ℝ) (1/256)) (x : ℝ) :
    Bound (large x d) s ((b s (1/256))^2/2*x^2) (1/4*(b s (1/256)*x^2)) ((1/4)^2*x^2) := by
  have l : 0 ≤ b s d := by unfold b;linarith only [p.2,w.1]
  have i : b s d ≤ b s (1/256) := by unfold b;linarith only [w.2]
  have e := oscillation x (db s d) (by norm_num : |(-1/4:ℝ)| ≤ 1/4) l
  exact ⟨e.smooth,e.value.trans (by gcongr),e.first.trans (by gcongr),e.second⟩

theorem whole (p : s ∈ Icc (0:ℝ) 1) (x : ℝ) :
    Bound (full x) s ((n s)^2/2*x^2) (n s*x^2) (x^2) := by
  have e := oscillation x (RadialCurve.dn s) (by norm_num : |(-1:ℝ)| ≤ 1)
    (by unfold n;linarith only [p.2])
  simpa only [one_pow,one_mul] using! e

theorem near (p : s ∈ Icc (0:ℝ) 1) (w : d ∈ Icc (0:ℝ) (1/256)) (x y : ℝ) :
    Bound (bill .near x y d) s (q0 s * area x y) (q1 s * area x y) (q2 s * area x y) := by
  have e := (((first p w x).mul (whole p y)).add ((whole p x).mul
    (first p w y))).add ((next p w x).mul (next p w y))
  unfold q0 q1 q2 area
  convert e using 1 <;> first | rfl | ring

theorem side (p : s ∈ Icc (0:ℝ) 1) (w : d ∈ Icc (0:ℝ) (1/256)) (x y : ℝ) :
    Bound (bill .side x y d) s (r0 s * y^2) (r1 s * y^2) (13/4*y^2) := by
  have e := (((first p w y).add (next p w y)).add (whole p y)).smul 2
    (by norm_num : |(2:ℝ)| ≤ 2)
  unfold r0 r1
  convert e using 1 <;> first | rfl | ring

def cost (q : Zone) (x y d : ℝ) := ProfileCurve.high.mul (bill q x y d)

theorem evaluation (q : Zone) (x y s d : ℝ) :
    (cost q x y d).fn s = price q x y s d := by cases q <;> rfl

def limit : Zone → ℝ
  | .near => 5
  | .side => 1/2
  | .high => 1

theorem bound {q : Zone} (u : Inside q x y) (p : s ∈ Icc (0:ℝ) 1)
    (w : d ∈ Icc (0:ℝ) (1/256)) :
    Smooth (cost q x y d) s ∧ |(cost q x y d).dd s| ≤ limit q * area x y := by
  have h := RadialCurve.upper p
  cases q with
  | near =>
    have e := h.mul (near p w x y)
    refine ⟨e.smooth,e.second.trans ?_⟩
    rw [limit]
    linarith only [mul_le_mul_of_nonneg_right (near_cost p.1 p.2) (area_nn x y)]
  | side =>
    have e := h.mul (side p w x y)
    refine ⟨e.smooth,e.second.trans ?_⟩
    rw [limit]
    linarith only [u.side,mul_le_mul_of_nonneg_right (side_cost p.1 p.2) (sq_nonneg y),
      sq_nonneg y]
  | high =>
    have e := h.mul (constant s 8 (by norm_num))
    refine ⟨e.smooth,e.second.trans ?_⟩
    rw [limit]
    linarith only [u.high,B2_high p.1 p.2]

end Dipolar.BillCurve
