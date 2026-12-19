module

public import Dipolar.GaussianMoment

/-!
# A rational lower bound on the mixed Fourier symbol

The coefficient list is the expansion of the trial polynomial,
checked by ring normalization. No numerical quadrature enters the bound.
-/

@[expose] public section
noncomputable section
open Real Filter Topology Dipolar.GaussianProduct Dipolar.GaussianTheta
open Dipolar.PlaneKernel
open Dipolar.MixedSymbol Dipolar.GaussianMoment MeasureTheory Set
namespace Dipolar.SharpSymbol

def coefficients (v : ℕ → ℝ) :=
  4 * v 2 + (-32) * v 5 + 1344/25 * v 8 +
    56 * v 10 + 18544/125 * v 11 + (-1568/5) * v 13 +
    (-1679281/2500) * v 14 + 16226/25 * v 16 + 21464/25 * v 17 +
    (-588) * v 19 + 4129/32 * v 20 + 1575/8 * v 22 +
    (-124727/80) * v 23 + 1669695/1024 * v 26 + (-1125/2) * v 29

theorem polynomial (q : ℝ) : ThetaMinorant.tangent q = coefficients (fun n => q^n) := by
  unfold ThetaMinorant.tangent ThetaMinorant.trial ThetaMinorant.lower coefficients
  ring

set_option maxHeartbeats 1600000 in
theorem integrates : Moment ThetaMinorant.tangent (coefficients radial) := by
  rw [funext polynomial]
  unfold coefficients
  repeat' first | apply Moment.add | apply Moment.scale | exact monomial (by decide)

set_option maxHeartbeats 1200000 in
theorem numeric : (91/200:ℝ) ≤ coefficients radial := by
  have h2 : 141421356/10^8 ≤ √2 := lower (by norm_num)
  have h5 : √5 ≤ 223606798/10^8 := upper (by norm_num) (by norm_num)
  have h8 : 282842712/10^8 ≤ √8 := lower (by norm_num)
  have h10 : 316227766/10^8 ≤ √10 := lower (by norm_num)
  have h11 : 331662479/10^8 ≤ √11 := lower (by norm_num)
  have h13 : √13 ≤ 360555128/10^8 := upper (by norm_num) (by norm_num)
  have h14 : √14 ≤ 374165739/10^8 := upper (by norm_num) (by norm_num)
  have h16 : 400000000/10^8 ≤ √16 := lower (by norm_num)
  have h17 : 412310562/10^8 ≤ √17 := lower (by norm_num)
  have h19 : √19 ≤ 435889895/10^8 := upper (by norm_num) (by norm_num)
  have h20 : 447213595/10^8 ≤ √20 := lower (by norm_num)
  have h22 : 469041575/10^8 ≤ √22 := lower (by norm_num)
  have h23 : √23 ≤ 479583153/10^8 := upper (by norm_num) (by norm_num)
  have h26 : 509901951/10^8 ≤ √26 := lower (by norm_num)
  have h29 : √29 ≤ 538516481/10^8 := upper (by norm_num) (by norm_num)
  unfold coefficients radial
  push_cast
  linarith only [h2,h5,h8,h10,h11,h13,h14,h16,h17,h19,h20,h22,h23,h26,h29]

theorem gap (x y : ℝ) : (91/200:ℝ) * corner x y ≤ symbol x y := by
  rw [representation]
  have t := (integrates.finite.mul_const (corner x y))
  refine (mul_le_mul_of_nonneg_right numeric (corner_nn x y)).trans ?_
  rw [← integrates.integral,← integral_mul_const]
  exact setIntegral_mono_on t (MixedSymbol.integrable _ _) measurableSet_Ioi
    (fun _ h => ThetaMinorant.estimate h x y)

end Dipolar.SharpSymbol
