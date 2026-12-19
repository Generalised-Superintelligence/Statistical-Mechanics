module

public import Thermal.SecantRoot

/-!
# A strip of relative pressures

The pure pressures are zero and z. At the old crossing adding a new
area layer increases both relative pressures. Their difference can
move by at most the larger of the two increments.
-/

@[expose] public section
noncomputable section

namespace Thermal.StripPair
open Thermal.SecantRoot

variable {e G x : ℝ} {n : ℕ} {a : Bool → ℝ} {p : ℝ → Bool → ℝ}

def diff (p : ℝ → Bool → ℝ) (z : ℝ) := p z false - p z true

theorem next (small : 8*e ≤ 1) (lip : 4*e*G ≤ 1)
    (balanced : a false - a true = x)
    (layer : ∀ i, 0 ≤ p x i - a i ∧ p x i - a i ≤ 2 * (e / ((n+1:ℕ):ℝ)^2))
    (slope : ∀ z ∈ strip x (radius n), ∀ t ∈ strip x (radius n), ∀ i,
      p z i - p t i ≤ e * (G * |z-t|)) :
    ∃ y, |y-x| ≤ step e n ∧ diff p y = y ∧
      ∀ w ∈ strip x (radius n), diff p w = w → w = y := by
  have split : step e n / 2 = 2 * (e / ((n+1:ℕ):ℝ)^2) := by unfold step; ring
  refine SecantRoot.root (fits (by linarith only [small]) n) ?_ ?_
  · rw [split,diff,abs_le]
    have b := layer true
    have d := layer false
    constructor <;> linarith only [b.1,b.2,d.1,d.2,balanced]
  · intro z h t u
    have b (i) := slope z h t u i
    have d (i) := slope t u z h i
    simp_rw [abs_sub_comm t z] at d
    have k := mul_le_mul_of_nonneg_right lip (abs_nonneg (z-t))
    rw [diff,diff,abs_le]
    constructor <;> linarith only [k,b true,b false,d true,d false]

end Thermal.StripPair
