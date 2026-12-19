module

public import Dipolar.PlaneKernel

/-!
# A spatial Taylor remainder for the inverse cube

The expansion variable is the relative change in squared distance.
A quadratic polynomial in that variable has degree four in the two
coordinates of a lattice shift. Factoring the error after squaring
avoids any appeal to a Fourier multiplier theorem.
-/

@[expose] public section
noncomputable section
open Real Dipolar.PlaneKernel
namespace Dipolar.LocalTaylor

def poly (x : ℝ) := 1 - 3*x/2 + 15*x^2/8

def factor (x : ℝ) := (225*x^4 + 315*x^3 - 21*x^2 + 105*x + 280)/64

theorem factorization (x : ℝ) :
    (poly x)^2 * (1+x)^3 - 1 = x^3 * factor x := by
  unfold poly factor
  ring

theorem cost {x : ℝ} (h : |x| ≤ 1) : |factor x| ≤ 15 := by
  have b (n : ℕ) : |x^n| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) h
  obtain ⟨a,c⟩ := abs_le.mp h
  obtain ⟨p,q⟩ := abs_le.mp (b 2)
  obtain ⟨r,s⟩ := abs_le.mp (b 3)
  obtain ⟨u,v⟩ := abs_le.mp (b 4)
  rw [abs_le,factor]
  constructor <;> linarith

theorem error {x : ℝ} (h : |x| ≤ 1/2) :
    |(1+x)^(-(3/2:ℝ)) - poly x| ≤ 480 * |x|^3 := by
  let y := (1+x)^(-(3/2:ℝ))
  have l := abs_le.mp h
  have r : 0 < 1+x := by linarith
  have e : y^2 * (1+x)^3 = 1 := by
    unfold y
    rw [← Real.rpow_mul_natCast r.le,← Real.rpow_natCast (1+x) 3,← Real.rpow_add r]
    norm_num
  have a : 1/4 ≤ y + poly x := by
    have n : 0 < y := by unfold y; positivity
    unfold poly
    nlinarith [sq_nonneg x]
  have w : 1/8 ≤ (1+x)^3 := by
    have z := pow_le_pow_left₀ (by norm_num : 0 ≤ (1:ℝ)/2)
      (show 1/2 ≤ 1+x by linarith) 3
    norm_num at z
    linarith only [z]
  have f : (y - poly x) * ((y + poly x) * (1+x)^3) = -(x^3 * factor x) := by
    linear_combination e - factorization x
  have g := mul_le_mul a w (by norm_num) (by linarith only [a])
  have u := mul_le_mul_of_nonneg_left g (abs_nonneg (y-poly x))
  rw [← abs_of_nonneg (show 0 ≤ (y+poly x)*(1+x)^3 by linarith only [g]),← abs_mul,
    f,abs_neg,abs_mul,abs_pow] at u
  change |y-poly x| ≤ _
  linarith only [u,mul_le_mul_of_nonneg_left (cost (h.trans (by norm_num))) (pow_nonneg (abs_nonneg x) 3)]

end Dipolar.LocalTaylor
