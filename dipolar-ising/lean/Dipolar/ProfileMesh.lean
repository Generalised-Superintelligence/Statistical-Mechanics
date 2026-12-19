module

public import Dipolar.BillCurve

/-!
# Uniform comparison with a fixed reference sum
-/

@[expose] public section
noncomputable section
open Set Dipolar.JumpCurve Dipolar.Frequency Dipolar.WindowProfile
open Dipolar.BillCurve Dipolar.Majorants Dipolar.RadialCurve
open Dipolar.WideProfile (B)
open Dipolar.WideEnclosure (A)
open Dipolar.TailMoments (width)
open Dipolar.OddMesh (mean)

namespace Dipolar.ProfileMesh

def curvature : Zone → ℝ
  | .near => 16
  | .side => 11
  | .high => 12
def edge : Zone → ℝ
  | .near => 2
  | .side => 1/8
  | .high => 1

def arc (q : Zone) (x y d : ℝ) := (core x y).sub (cost q x y d)

variable {q : Zone} {s x y d : ℝ} {h : ℕ}

theorem evaluation (q : Zone) (x y d : ℝ) : (arc q x y d).fn = value q x y d := by
  ext s
  change A s * gap x y s + B s * gap x y (n s) - (cost q x y d).fn s = _
  rw [BillCurve.evaluation]
  rfl

theorem leading (p : s ∈ Ioc (0:ℝ) (1/64)) : q0 s ≤ 5/2 ∧ r0 s ≤ 7 := by
  have l : 0 ≤ a s 0 := by unfold a;linarith only [p.2]
  have r : a s 0 ≤ 1 := by unfold a;linarith only [p.1]
  have m : 0 ≤ b s (1/256) := by unfold b;linarith only [p.2]
  have t : b s (1/256) ≤ 257/256 := by unfold b;linarith only [p.1]
  have i : 0 ≤ n s := by unfold n;linarith only [p.2]
  have j : n s ≤ 2 := by unfold n;linarith only [p.1]
  have u : (a s 0)^2 ≤ 1 := pow_le_one₀ l r
  have v := pow_le_pow_left₀ i j 2
  constructor
  · unfold q0
    linarith only [mul_le_mul u v (sq_nonneg _) zero_le_one,pow_le_pow_left₀ m t 4]
  · unfold r0
    linarith only [u,v,pow_le_pow_left₀ m t 2]

theorem initial (u : Inside q x y) (w : d ∈ Icc (0:ℝ) (1/256))
    (p : s ∈ Ioc (0:ℝ) (1/64)) :
    |(arc q x y d).fn s| ≤ edge q * area x y * s := by
  have g : s ∈ Icc (0:ℝ) 1 := ⟨p.1.le,p.2.trans (by norm_num)⟩
  have b := (upper g).value.trans (small_B p.1.le p.2)
  have r := area_nn x y
  have t := p.1
  cases q with
  | near =>
    have c := (near g w x y).value.trans
      (mul_le_mul_of_nonneg_right (leading p).1 r)
    apply le_trans (minus (RadialCurve.initial x y p) (times b c))
    rw [edge]
    exact le_of_eq (by ring)
  | side =>
    have c := (side g w x y).value.trans
      (mul_le_mul_of_nonneg_right (leading p).2 (sq_nonneg y))
    apply le_trans (minus (side_initial u p) (times b c))
    rw [edge]
    linarith only [mul_le_mul_of_nonneg_right u.side t.le,mul_nonneg r t.le]
  | high =>
    apply le_trans (minus (RadialCurve.initial x y p)
      (times b (show |(8:ℝ)| ≤ 8 by norm_num)))
    rw [edge]
    linarith only [mul_le_mul_of_nonneg_right u.high t.le,t]

theorem regular (u : Inside q x y) (w : d ∈ Icc (0:ℝ) (1/256)) :
    MeshError.Estimate (value q x y d) (curvature q*area x y) (edge q*area x y) := by
  have a := area_nn x y
  rw [← evaluation]
  apply TaylorControl.control (g:=(arc q x y d).d) (h:=(arc q x y d).dd)
  · intro t j
    exact ((estimate x y j).1).sub ((bound u (Ioc_subset_Icc_self j) w).1)
  · intro t j
    have e : 51/5 + limit q ≤ curvature q := by cases q <;> norm_num [limit,curvature]
    apply le_trans (minus (estimate x y j).2 (bound u (Ioc_subset_Icc_self j) w).2)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right e a
  · exact fun _ p => initial u w p
  · exact mul_nonneg (by cases q <;> norm_num [curvature]) a
  · exact mul_nonneg (by cases q <;> norm_num [edge]) a

def error : Zone → ℝ
  | .near => 1/1000
  | .side => 13/25000
  | .high => 7/10000

theorem uniform (u : Inside q x y) (w : d ∈ Icc (0:ℝ) (1/256))
    (t : 32 ≤ width h) :
    |mean h (value q x y d) - mean 96 (value q x y d)| ≤ error q * area x y := by
  apply le_trans (MeshError.comparison (regular u w) t (k:=96) (by norm_num [width]))
  have j : (32:ℝ)^2 ≤ width h^2 := pow_le_pow_left₀ (by norm_num) t _
  have i := one_div_le_one_div_of_le (by norm_num) j
  have g : 0 ≤ curvature q/24 + edge q/8 := by cases q <;> norm_num [curvature,edge]
  rw [show curvature q*area x y/24+edge q*area x y/8 =
    (curvature q/24+edge q/8)*area x y by ring,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (area_nn _ _)
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_left i _) g)
  cases q <;> norm_num [width,error,curvature,edge]

end Dipolar.ProfileMesh
