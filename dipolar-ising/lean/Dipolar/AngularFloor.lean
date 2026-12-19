module

public import Dipolar.AngularPrefix

/-!
# Explicit polynomial lower bounds for the heat kernel

The right tail starts after the fifth even and third odd factor.
On the left we can stop two even factors earlier.
-/

@[expose] public section
noncomputable section
open Real Filter Topology
open Dipolar.GaussianProduct Dipolar.GaussianTheta Dipolar.AngularProduct
open scoped Classical
open Dipolar.CentralProduct Dipolar.AngularTail Dipolar.AngularPrefix
namespace Dipolar.AngularFloor

def core (q : ℝ) := (1-q^2)*(1-q^4)^2*(1-q^6)^2
def leftWeight (q : ℝ) := 8 * (1-q^2-2*q^8-4*q^5) * core q
def high (q : ℝ) := core q * (1-q^8)^2*(1-q^10)^2
def rightWeight (q : ℝ) := 8 * (1-q^2-2*q^12-2*q^14) * high q

variable {q x y z : ℝ}

theorem three_even (q : ℝ) : (1-q^2) * core q = evenPart q 3 ^ 2 := by
  simp only [evenPart,core,mul_pow,factor]
  ring

theorem five_even (q : ℝ) : (1-q^2) * high q = evenPart q 5 ^ 2 := by
  rw [high,← mul_assoc,← mul_assoc,three_even]
  simp only [evenPart,mul_pow,factor]
  ring

theorem nonneg (l : q < 1) (p : 0 < q) : 0 ≤ core q := by
  have h : 0 < 1-q^2 := by nlinarith
  unfold core
  positivity

theorem left_bound (p : 0 < q) (l : q < 1)
    (b : coord x + coord y = coord z + coord π) (h : 0 ≤ gap x y z π) :
    leftWeight q * first q (coord z) * (2*gap x y z π) ≤
      theta q x * theta q y - theta q z * theta q π := by
  have price (r : ℝ) (a : 0 < r) (_ : r ≤ factor q 2) :
      1 - 4*r ≤ multiplier r z * multiplier r π := by
    refine le_trans ?_ (pair_lower a.le z π)
    linarith only [sq_nonneg r,sq_nonneg (r*(r-2))]
  have j := two p l b
  have t : 16 * gap x y z π * first q (coord z) ≤ delta q x y z π 2 := by
    rw [first,← AngularPrefix.left]
    exact le_trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (AngularPrefix.lower q p.le z π)))
      (by positivity)) j
  have u : 0 ≤ first q (coord z) := by
    rw [first,← AngularPrefix.left]
    exact mul_nonneg (sq_nonneg _) (AngularPrefix.lower _ (by positivity) _ _)
  let e := core q * (16*gap x y z π * first q (coord z))
  have e0 : 0 ≤ e := mul_nonneg (nonneg l p) (by positivity)
  have a : (1-q^2)*e ≤ mass q x y z π 2 3 := by
    dsimp [e,mass]
    rw [← mul_assoc,three_even]
    exact mul_le_mul_of_nonneg_left t (sq_nonneg _)
  refine le_trans (le_of_eq ?_) (truncation p l b h (by norm_num : (0:ℝ) ≤ 4) price (by decide) e0 a)
  unfold e leftWeight toll factor
  ring

theorem right_bound (p : 0 < q) (l : q < 1)
    (b : coord x + coord y = coord z + coord 0) (h : 0 ≤ gap x y z 0) :
    rightWeight q * three q (coord z) * (2*gap x y z 0) ≤
      theta q x * theta q y - theta q z * theta q 0 := by
  have price (r : ℝ) (a : 0 < r) (g : r ≤ factor q 3) :
      1 - (2*factor q 3)*r ≤ multiplier r z * multiplier r 0 := by
    change _ ≤ prod r z 0
    rw [AngularPrefix.right,top]
    have t := (AngularProduct.range z).1
    linarith only [show 0 ≤ 4*r*(1+r)^2*coord z by positivity,
      mul_le_mul_of_nonneg_right g a.le,sq_nonneg (r^2)]
  have t := extra p l b h
  simp only [AngularPrefix.right] at t
  have u : 0 ≤ three q (coord z) := by
    unfold three top
    have := (AngularProduct.range z).1
    positivity
  let e := high q * (16*gap x y z 0 * three q (coord z))
  have e0 : 0 ≤ e := by
    dsimp [e,high]
    have := nonneg l p
    positivity
  have a : (1-q^2)*e ≤ mass q x y z 0 3 5 := by
    dsimp [e,mass]
    rw [← mul_assoc,five_even]
    exact mul_le_mul_of_nonneg_left t (sq_nonneg _)
  refine le_trans (le_of_eq ?_) (truncation p l b h
    (mul_pos (by norm_num : (0:ℝ) < 2) (factor_pos p 3)).le price (by decide) e0 a)
  unfold e rightWeight toll factor
  ring

end Dipolar.AngularFloor
