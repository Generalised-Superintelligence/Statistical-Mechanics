module

public import Dipolar.QuadraticTheta

/-!
# A rational lower bound for the first spatial differences

A signed sum of 22 Gaussian moments suffices. The coefficient list
is checked by expanding the polynomial, and all radical bounds are
proved by integer arithmetic.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Dipolar.PlaneKernel Dipolar.MixedSymbol
open Dipolar.GaussianMoment
namespace Dipolar.DifferenceMoment

def coefficients (v : ℕ → ℝ) :=
  (8) * v 5 + (-32) * v 8 + (-64) * v 10 +
    (312) * v 13 + (224) * v 15 + (-1344) * v 18 +
    (-608) * v 20 + (3360) * v 23 + (1840) * v 25 +
    (-5376) * v 28 + (-4928) * v 30 + (5712) * v 33 +
    (9184) * v 35 + (-4032) * v 38 + (-11264) * v 40 +
    (1824) * v 43 + (8968) * v 45 + (-480) * v 48 +
    (-4480) * v 50 + (56) * v 53 + (1280) * v 55 +
    (-160) * v 60

set_option maxHeartbeats 1200000 in
theorem polynomial (q : ℝ) : QuadraticTheta.cross q = coefficients (fun n => q^n) := by
  unfold QuadraticTheta.cross ThetaMinorant.lower QuadraticTheta.curvature coefficients
  ring

set_option maxHeartbeats 2200000 in
theorem integrates : Moment QuadraticTheta.cross (coefficients radial) := by
  rw [funext polynomial]
  unfold coefficients
  repeat' first | apply Moment.add | apply Moment.scale | exact monomial (by decide)

set_option maxHeartbeats 1800000 in
theorem numeric : (47/1000:ℝ) ≤ coefficients radial := by
  have h5 : 223606797749/10^11 ≤ √5 := GaussianMoment.lower (by norm_num)
  have h8 : √8 ≤ 282842712475/10^11 := GaussianMoment.upper (by norm_num) (by norm_num)
  have h10 : √10 ≤ 316227766017/10^11 := GaussianMoment.upper (by norm_num) (by norm_num)
  have h13 : 360555127546/10^11 ≤ √13 := GaussianMoment.lower (by norm_num)
  have h15 : 387298334620/10^11 ≤ √15 := GaussianMoment.lower (by norm_num)
  have h18 : √18 ≤ 424264068712/10^11 := GaussianMoment.upper (by norm_num) (by norm_num)
  have h20 : √20 ≤ 447213595500/10^11 := GaussianMoment.upper (by norm_num) (by norm_num)
  have h23 : 479583152331/10^11 ≤ √23 := GaussianMoment.lower (by norm_num)
  have h25 : 500000000000/10^11 ≤ √25 := GaussianMoment.lower (by norm_num)
  have h28 : √28 ≤ 529150262213/10^11 := GaussianMoment.upper (by norm_num) (by norm_num)
  have h30 : √30 ≤ 547722557506/10^11 := GaussianMoment.upper (by norm_num) (by norm_num)
  have h33 : 574456264653/10^11 ≤ √33 := GaussianMoment.lower (by norm_num)
  have h35 : 591607978309/10^11 ≤ √35 := GaussianMoment.lower (by norm_num)
  have h38 : √38 ≤ 616441400297/10^11 := GaussianMoment.upper (by norm_num) (by norm_num)
  have h40 : √40 ≤ 632455532034/10^11 := GaussianMoment.upper (by norm_num) (by norm_num)
  have h43 : 655743852430/10^11 ≤ √43 := GaussianMoment.lower (by norm_num)
  have h45 : 670820393249/10^11 ≤ √45 := GaussianMoment.lower (by norm_num)
  have h48 : √48 ≤ 692820323028/10^11 := GaussianMoment.upper (by norm_num) (by norm_num)
  have h50 : √50 ≤ 707106781187/10^11 := GaussianMoment.upper (by norm_num) (by norm_num)
  have h53 : 728010988928/10^11 ≤ √53 := GaussianMoment.lower (by norm_num)
  have h55 : 741619848709/10^11 ≤ √55 := GaussianMoment.lower (by norm_num)
  have h60 : √60 ≤ 774596669242/10^11 := GaussianMoment.upper (by norm_num) (by norm_num)
  unfold coefficients radial
  push_cast
  linarith only [h5,h8,h10,h13,h15,h18,h20,h23,h25,h28,h30,h33,h35,h38,h40,h43,h45,h48,h50,h53,h55,h60]

def gradient (x y : ℝ) := corner x y * ((1+cos x)+(1+cos y))

theorem bound (x y : ℝ) :
    91/200 * corner x y + 47/1000 * gradient x y ≤ symbol x y := by
  have a := SharpSymbol.integrates.finite.mul_const (corner x y)
  have b := integrates.finite.mul_const (gradient x y)
  have p : 0 ≤ gradient x y := mul_nonneg (corner_nn _ _) (by
    linarith only [neg_one_le_cos x,neg_one_le_cos y])
  refine (add_le_add (mul_le_mul_of_nonneg_right SharpSymbol.numeric (corner_nn x y))
    (mul_le_mul_of_nonneg_right numeric p)).trans ?_
  rw [representation,← SharpSymbol.integrates.integral,← integrates.integral,
    ← integral_mul_const,← integral_mul_const,← integral_add a b]
  refine setIntegral_mono_on (a.add b) (MixedSymbol.integrable _ _) measurableSet_Ioi ?_
  intro t h
  rw [factorization h]
  have e := mul_le_mul_of_nonneg_left (QuadraticTheta.estimate h x y) (density_nn h)
  simp only [mul_add (density t),← mul_assoc,gradient] at e ⊢
  exact e

end Dipolar.DifferenceMoment
