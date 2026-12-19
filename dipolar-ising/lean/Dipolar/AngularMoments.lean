module

public import Dipolar.LowerIntercept
public import Dipolar.LowerSlope
public import Dipolar.UpperIntercept
public import Dipolar.UpperSlope
public import Dipolar.UpperCurvature

/-!
# Integrating the two angular estimates

The variable is a coordinate of the edge point. All coefficients
are integrals of finite polynomials in the heat parameter.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open Dipolar.AngularProduct Dipolar.AngularFloor Dipolar.AngularPrefix
open Dipolar.ExactPowers Dipolar.QuarterIntegral Dipolar.PlaneKernel
open Dipolar.FourierSquare
namespace Dipolar.AngularMoments

theorem left_formula (q s : ℝ) :
    leftWeight q * first q s = LowerIntercept.poly q + LowerSlope.poly q*s := by
  unfold first AngularPrefix.bottom LowerIntercept.poly LowerSlope.poly
  ring

set_option maxHeartbeats 1000000 in
theorem right_formula (q w : ℝ) :
    rightWeight q * three q w =
      UpperIntercept.poly q + UpperSlope.poly q*w + UpperCurvature.poly q*w^2 := by
  unfold three top UpperIntercept.poly UpperSlope.poly UpperCurvature.poly
  ring

variable {x y z : ℝ}

theorem left_sum (s : ℝ) (h : 0 ≤ s) :
    IntegrableOn (fun t => density t * (leftWeight (exp (-t)) * first (exp (-t)) s)) (Ioi 0) ∧
    834/1000+134/1000*s ≤ ∫ t in Ioi 0, density t * (leftWeight (exp (-t)) * first (exp (-t)) s) := by
  obtain ⟨i,a⟩ := LowerIntercept.integrate
  obtain ⟨j,b⟩ := LowerSlope.integrate
  simp only [left_formula,mul_add,← mul_assoc]
  refine ⟨i.add (j.mul_const _),?_⟩
  rw [integral_add i (j.mul_const _),integral_mul_const]
  exact add_le_add a.le (mul_le_mul_of_nonneg_right b.le h)

theorem right_sum (w : ℝ) (h : 0 ≤ w) :
    IntegrableOn (fun t => density t * (rightWeight (exp (-t)) * three (exp (-t)) w)) (Ioi 0) ∧
    114/100+78/100*w+319/1000*w^2 ≤
      ∫ t in Ioi 0, density t * (rightWeight (exp (-t)) * three (exp (-t)) w) := by
  obtain ⟨i,a⟩ := UpperIntercept.integrate
  obtain ⟨j,b⟩ := UpperSlope.integrate
  obtain ⟨k,c⟩ := UpperCurvature.integrate
  simp only [right_formula,mul_add,← mul_assoc]
  have t := (i.add (j.mul_const w)).add (k.mul_const (w^2))
  refine ⟨t,?_⟩
  have s : IntegrableOn (fun t => density t * UpperIntercept.poly (exp (-t)) +
      density t * UpperSlope.poly (exp (-t))*w) (Ioi 0) := i.add (j.mul_const w)
  rw [integral_add s (k.mul_const _),
    integral_add i (j.mul_const _),integral_mul_const,integral_mul_const]
  exact add_le_add (add_le_add a.le (mul_le_mul_of_nonneg_right b.le h))
    (mul_le_mul_of_nonneg_right c.le (sq_nonneg _))

theorem left (b : coord x + coord y = coord z + coord π) (h : 0 ≤ gap x y z π) :
    dipole z π + (834/1000 + 134/1000 * coord z) * gap x y z π ≤ dipole x y := by
  obtain ⟨i,c⟩ := left_sum _ (AngularProduct.range z).1
  have e : (∫ t in Ioi 0, density t * (leftWeight (exp (-t)) * first (exp (-t)) (coord z))) *
      (2 * gap x y z π) ≤ 2*(dipole x y-dipole z π) := by
    rw [← integral_mul_const,← integrated]
    refine integral_mono_ae (i.mul_const _) (integrable x y z π) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [factorization ht,mul_assoc]
    exact mul_le_mul_of_nonneg_left (left_bound (exp_pos _)
      (exp_lt_one_iff.mpr (neg_neg_of_pos ht)) b h) (density_nn ht)
  linarith only [e,mul_le_mul_of_nonneg_right c h]

theorem right (b : coord x + coord y = coord z + coord 0) (h : 0 ≤ gap x y z 0) :
    dipole z 0 + (114/100 + 78/100 * coord z + 319/1000 * coord z^2) * gap x y z 0 ≤
      dipole x y := by
  obtain ⟨i,c⟩ := right_sum _ (AngularProduct.range z).1
  have e : (∫ t in Ioi 0, density t * (rightWeight (exp (-t)) * three (exp (-t)) (coord z))) *
      (2 * gap x y z 0) ≤ 2*(dipole x y-dipole z 0) := by
    rw [← integral_mul_const,← integrated]
    refine integral_mono_ae (i.mul_const _) (integrable x y z 0) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [factorization ht,mul_assoc]
    exact mul_le_mul_of_nonneg_left (right_bound (exp_pos _)
      (exp_lt_one_iff.mpr (neg_neg_of_pos ht)) b h) (density_nn ht)
  linarith only [e,mul_le_mul_of_nonneg_right c h]

end Dipolar.AngularMoments
