module

public import Dipolar.OffsetMix

/-!
# Stability under perturbing the two weights

At the outer node the price involves only the second frequency.
The corresponding directional estimate is sharper than bounding
both frequencies by the maximum allowed radius.
-/

@[expose] public section
noncomputable section
open Dipolar.WindowProfile Dipolar.Frequency Dipolar.JumpCurve
open Dipolar.WideEnclosure (A)
open Dipolar.WideProfile (B)
open Dipolar.Majorants

namespace Dipolar.PriceControl

variable {x y s d U V : ℝ} {q : Zone}

def first : Zone → ℝ
  | .side => 1/52500
  | _ => 1/7500

def last : Zone → ℝ
  | .side => 41/1680000
  | _ => 41/100000

theorem short (u : Inside q x y) (p : 0 ≤ s) (t : s ≤ 1)
    (v : s^2 * |U-A s| ≤ 1/625) :
    |(U-A s) * gap x y s| ≤ first q * area x y := by
  have w : s^2 ≤ 1 := by nlinarith only [p,t]
  have c := times (le_refl |U-A s|) (cancellation x y p)
  have e : |(U-A s) * gap x y s| ≤ 1/7500 * area x y := by
    refine c.trans ?_
    have a := mul_le_mul_of_nonneg_right v (sq_nonneg s)
    have b : |U-A s| * s^4 ≤ 1/625 := by linarith only [w,a]
    linarith only [mul_le_mul_of_nonneg_right b (area_nn x y)]
  cases q with
  | near | high => exact e
  | side =>
    refine (times (le_refl |U-A s|) (directional x y s)).trans ?_
    rw [first]
    linarith only [u.side,mul_le_mul_of_nonneg_right v (sq_nonneg y)]

theorem small (x : ℝ) (u : s ∈ Set.Icc (0:ℝ) 1) : |drop x s| ≤ x^2/2 := by
  have l : s^2 ≤ 1 := by nlinarith only [u.1,u.2]
  exact (drop_le x s).trans (by linarith only [mul_le_mul_of_nonneg_right l (sq_nonneg x)])

theorem near (x y : ℝ)
    (l : a s d ∈ Set.Icc (0:ℝ) 1) (r : b s d ∈ Set.Icc (0:ℝ) 1) :
    |fee .near x y s d| ≤ ((n s)^2/2+1/4)*area x y := by
  have e := plus (plus (times (small x l) (drop_le y (n s)))
    (times (drop_le x (n s)) (small y l))) (times (small x r) (small y r))
  exact e.trans (le_of_eq (by unfold area;ring))

theorem transverse (u : Inside q x y) (p : s ∈ Set.Icc (0:ℝ) 1)
    (l : a s d ∈ Set.Icc (0:ℝ) 1) (r : b s d ∈ Set.Icc (0:ℝ) 1) (e : q ≠ .side) :
    |gap x y (n s) - fee q x y s d| ≤ ((n s)^4/12+(n s)^2/2+1/4)*area x y := by
  have g := cancellation x y (show 0 ≤ n s by unfold n;linarith only [p.2])
  have k : |fee q x y s d| ≤ ((n s)^2/2+1/4)*area x y := by
    cases q with
    | near => exact near x y l r
    | side => contradiction
    | high =>
      rw [fee,abs_of_pos (by norm_num : (0:ℝ)<8)]
      linarith only [u.high,mul_nonneg (sq_nonneg (n s)) (area_nn x y)]
  exact (minus g k).trans (le_of_eq (by ring))

theorem side (x y : ℝ) (l : a s d ∈ Set.Icc (0:ℝ) 1) (r : b s d ∈ Set.Icc (0:ℝ) 1) :
    |gap x y (n s) - fee .side x y s d| ≤ (2*(n s)^2+2)*y^2 := by
  have k := times (show |(2:ℝ)| ≤ 2 by norm_num)
    (plus (plus (small y l) (small y r)) (drop_le y (n s)))
  exact (minus (directional x y (n s)) k).trans (le_of_eq (by ring))

theorem long (u : Inside q x y) (p : s ∈ Set.Icc (0:ℝ) 1)
    (l : a s d ∈ Set.Icc (0:ℝ) 1) (r : b s d ∈ Set.Icc (0:ℝ) 1)
    (v : |V-B s| ≤ 41/100000*s) :
    |(V-B s)*(gap x y (n s)-fee q x y s d)| ≤ last q*area x y := by
  by_cases e : q = .side
  · subst q
    refine (times v (side x y l r)).trans ?_
    rw [last]
    linarith only [u.side,mul_le_mul_of_nonneg_right (side_error p.1 p.2) (sq_nonneg y)]
  · refine (times v (transverse u p l r e)).trans ?_
    rw [show last q = 41/100000 by cases q <;> first | rfl | contradiction]
    linarith only [mul_le_mul_of_nonneg_right (cost_error p.1 p.2) (area_nn x y)]

end Dipolar.PriceControl
