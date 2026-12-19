module

public import Dipolar.PriceControl

/-!
# A lower estimate for each paired physical contribution

The two angular errors are weighted before they are added. In
particular the 1/s² singularity cancels against the squared length
in the radial comparison, even at the very first mesh point.
-/

@[expose] public section
noncomputable section
open Dipolar.WindowProfile Dipolar.Frequency Dipolar.JumpCurve Dipolar.PriceControl
open Dipolar.WideEnclosure (A)
open Dipolar.WideProfile (B F)

namespace Dipolar.PriceTransfer

variable {x y s d U V P Q : ℝ} {q : Zone}

theorem short_size (p : 0 < s) (t : s < 1) (v : s^2 * |U-A s| ≤ 1/625) :
    |U| * s^2 ≤ 1001/500 := by
  obtain ⟨l,r,_⟩ := ProfileBounds.size p.le t
  have e : A s*s^2 = 2-F s*s^2 := by unfold A;field_simp
  have j : F s*s^2 ≤ 3/2 := by
    have a : s^2 ≤ 1 := by nlinarith only [p,t]
    linarith only [mul_le_mul_of_nonneg_right r (sq_nonneg s),a]
  have k : 0 ≤ F s*s^2 := mul_nonneg (by linarith only [l]) (sq_nonneg _)
  rw [← abs_of_nonneg (sq_nonneg s),← abs_mul,abs_le]
  have b := mul_le_mul_of_nonneg_left (le_abs_self (U-A s)) (sq_nonneg s)
  have c := mul_le_mul_of_nonneg_left (neg_le_abs (U-A s)) (sq_nonneg s)
  constructor <;> linarith only [e,j,k,v,b,c]

theorem long_size (p : 0 ≤ s) (t : s < 1) (v : |V-B s| ≤ 41/100000*s) :
    |V| * (n s)^2 ≤ 101/100 := by
  have z := (ProfileBounds.size p t).2.2.1
  have a : |V| ≤ B s + 41/100000*s := by
    obtain ⟨l,r⟩ := abs_le.mp v
    rw [abs_le]
    constructor <;> linarith only [l,r,z]
  exact (mul_le_mul_of_nonneg_right a (sq_nonneg _)).trans (Majorants.weighted_length p t.le)

theorem perturb {u v f g c e w : ℝ}
    (a : |u| * w ≤ c) (b : |f-g| ≤ w/10240*area x y)
    (z : |(u-v)*g| ≤ e*area x y) :
    v*g-u*f ≤ (c/10240+e)*area x y := by
  have t := (abs_le.mp (times (le_refl |u|) b)).1
  have j := (abs_le.mp z).1
  linarith only [t,j,mul_le_mul_of_nonneg_right a (area_nn x y)]

def spare : Zone → ℝ
  | .near => 1/1000
  | .side => 0
  | .high => 13/100000

theorem room (q : Zone) :
    (1001/500/10240 + first q) + (101/100/10240 + last q) ≤ OffsetMix.reserve q - spare q := by
  cases q <;> norm_num [OffsetMix.reserve,spare,first,last]

theorem paired (u : Inside q x y) (p : 0 < s) (t : s < 1)
    (l : a s d ∈ Set.Icc (0:ℝ) 1) (r : b s d ∈ Set.Icc (0:ℝ) 1)
    (v : s^2 * |U-A s| ≤ 1/625) (w : |V-B s| ≤ 41/100000*s)
    (e : |P-gap x y s| ≤ s^2/10240*area x y)
    (f : |Q-gap x y (n s)| ≤ (n s)^2/10240*area x y) :
    value q x y d s - (OffsetMix.reserve q - spare q)*area x y ≤
      U*P + V*(Q-fee q x y s d) := by
  have j := perturb (short_size p t v) e (short u p.le t.le v)
  have z : |(Q-fee q x y s d) - (gap x y (n s)-fee q x y s d)| ≤
      (n s)^2/10240*area x y := by rw [sub_sub_sub_cancel_right];exact f
  have k := perturb (long_size p.le t w) z (long u ⟨p.le,t.le⟩ l r w)
  unfold value price
  linarith only [j,k,mul_le_mul_of_nonneg_right (room q) (area_nn x y)]

end Dipolar.PriceTransfer
