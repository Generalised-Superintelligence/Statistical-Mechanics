module

public import Dipolar.MixedTaylor
public import Dipolar.ReferenceCode

/-!
# Error in replacing the three charges by finite polynomials
-/

@[expose] public section
noncomputable section
open Dipolar.SeriesTail Dipolar.MixedTaylor Dipolar.WindowProfile
open Dipolar.JumpCurve Dipolar.Frequency

namespace Dipolar.TaylorPrice

def feeT (q : Zone) (x y s d : ℝ) :=
  match q with
  | .near => jump 32 x (a s d)*jump 16 y (n s) + jump 32 x (n s)*jump 16 y (a s d) +
      jump 32 x (b s d)*jump 16 y (b s d)
  | .side => 2*(jump 16 y (a s d)+jump 16 y (b s d)+jump 16 y (n s))
  | .high => 8

variable {x y s d u v : ℝ} {q : Zone}

theorem ep : 0 ≤ eps := by norm_num [eps]

theorem node (p : s ∈ Set.Icc (0:ℝ) 1) (e : d ∈ Set.Icc (0:ℝ) (1/256)) :
    (a s d)^2 ≤ 4 ∧ (b s d)^2 ≤ 4 ∧ (n s)^2 ≤ 4 := by
  obtain ⟨l,r⟩ := p
  obtain ⟨j,k⟩ := e
  have t (z : ℝ) (a : 0 ≤ z) (b : z ≤ 2) : z^2 ≤ 4 := by nlinarith
  unfold a b n
  exact ⟨t _ (by linarith) (by linarith),t _ (by linarith) (by linarith),
    t _ (by linarith) (by linarith)⟩

theorem left (w : Inside q x y) (t : u^2 ≤ 4) :
    |drop x u - jump 32 x u| ≤ eps*x^2 := by
  apply ordinary t _ horizontal
  have h := mul_le_mul_of_nonneg_right t (sq_nonneg x)
  linarith only [w.limit,sq_nonneg y,h]

theorem right (w : Inside q x y) (t : v^2 ≤ 4) :
    |drop y v - jump 16 y v| ≤ eps*y^2 := by
  apply ordinary t _ vertical
  linarith only [w.top,mul_le_mul_of_nonneg_right t (sq_nonneg y)]

theorem product (w : Inside q x y) (i : u^2 ≤ 4) (j : v^2 ≤ 4) :
    |drop x u*drop y v - jump 32 x u*jump 16 y v| ≤ 5*eps*area x y := by
  have l : |drop x u| ≤ 2*x^2 :=
    (drop_le x u).trans (by linarith only [mul_le_mul_of_nonneg_right i (sq_nonneg x)])
  have r : |drop y v| ≤ 2*y^2 :=
    (drop_le y v).trans (by linarith only [mul_le_mul_of_nonneg_right j (sq_nonneg y)])
  have t : |jump 32 x u| ≤ 3*x^2 := by
    have g := minus l (left w i)
    rw [sub_sub_cancel] at g
    unfold eps at g
    linarith only [g,sq_nonneg x]
  rw [show drop x u*drop y v - jump 32 x u*jump 16 y v =
      (drop x u-jump 32 x u)*drop y v + jump 32 x u*(drop y v-jump 16 y v) by ring]
  exact (plus (times (left w i) r) (times t (right w j))).trans (le_of_eq (by unfold area;ring))

theorem error (w : Inside q x y) (p : s ∈ Set.Icc (0:ℝ) 1) (e : d ∈ Set.Icc (0:ℝ) (1/256)) :
    |fee q x y s d - feeT q x y s d| ≤ 15*eps*area x y := by
  obtain ⟨l,r,k⟩ := node p e
  cases q with
  | near =>
    rw [fee,feeT,add_sub_add_comm,add_sub_add_comm]
    exact (plus (plus (product w l k) (product w k l)) (product w r r)).trans (le_of_eq (by ring))
  | side =>
    rw [fee,feeT,← mul_sub,add_sub_add_comm,add_sub_add_comm]
    refine (times (show |(2:ℝ)| ≤ 2 by norm_num)
      (plus (plus (right w l) (right w r)) (right w k))).trans ?_
    unfold eps
    linarith only [w.side,sq_nonneg y]
  | high =>
    rw [fee,feeT,sub_self,abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) ep) (area_nn x y)

end Dipolar.TaylorPrice
