module

public import Dipolar.AngularRatio

/-!
# Quarter-turn comparison on the larger triangle
-/

@[expose] public section
noncomputable section
open Real Dipolar.SecondPolynomial Dipolar.SecondData
open MeasureTheory Set
open Dipolar.GaussianProduct Dipolar.GaussianTheta Dipolar.PlaneKernel
open Dipolar.AngularProduct Dipolar.QuarterEdge
open Dipolar.QuarterIntegral (series integrate)
open Dipolar.FourierSquare (dipole)
namespace Dipolar.SecondQuarter

variable {q x y u v : ℝ}

theorem pair (a : X x + X y ≤ 3/2) (r : ℝ) (p : 0 < r) :
    multiplier r (π/2) ^ 2 ≤ multiplier r x * multiplier r y := by
  have m := (AngularRatio.bounds p.le).1
  have h := (AngularRatio.bounds p.le).2
  have w := mul_nonneg (SecondPolynomial.range x).1 (SecondPolynomial.range y).1
  rw [AngularRatio.product]
  refine le_mul_of_one_le_right (sq_nonneg _) ?_
  have k := mul_nonneg m (sub_nonneg.mpr h)
  have b := mul_nonneg (add_nonneg m (sq_nonneg (AngularRatio.ratio r))) (sub_nonneg.mpr a)
  unfold AngularRatio.edge AngularRatio.base AngularRatio.slope
  linarith only [k,b,mul_nonneg (sq_nonneg (AngularRatio.ratio r)) w]

theorem compare (p : 0 < q) (lt : q < 1) (a : X x + X y ≤ 3/2)
    (eq : coord x + coord y = coord u + coord v) (h : 0 ≤ gap x y u v) :
    poly q * (2 * gap x y u v) ≤ theta q x * theta q y - theta q u * theta q v := by
  have t := product_comparison (pair a) (by rw [multiplier,cos_pi_div_two];positivity)
    p lt eq h
  simp only [multiplier,cos_pi_div_two,mul_zero,add_zero] at t
  have d : poly q * (1+q^2)^2 ≤ 8*q^2 * theta q (π/2)^2 := by
    rw [poly,mul_assoc (8*q^2),mul_assoc (8*q^2)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right (estimate p lt)
      (show 0 ≤ test q*(1+q^2)^2 by unfold test;positivity),
      sq_nonneg (theta q (π/2) - test q*(1+q^2)^2)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (1+q^2)^2)
  linarith only [t,mul_le_mul_of_nonneg_right d h]

theorem edge (a : X x + X y ≤ 3/2)
    (eq : coord x + coord y = coord u + coord v) (h : 0 ≤ gap x y u v) :
    dipole u v + 116/100 * gap x y u v ≤ dipole x y := by
  obtain ⟨i,c⟩ := integrate terms (by simp [terms])
  have e : (∫ s in Ioi 0, density s * series terms (exp (-s))) *
      (2 * gap x y u v) ≤ 2*(dipole x y-dipole u v) := by
    rw [← integral_mul_const,← FourierSquare.integrated]
    refine integral_mono_ae (i.mul_const _) (FourierSquare.integrable x y u v) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    rw [FourierSquare.factorization hs,mul_assoc,expansion]
    exact mul_le_mul_of_nonneg_left (compare (exp_pos _)
      (exp_lt_one_iff.mpr (neg_neg_of_pos hs)) a eq h) (density_nn hs)
  rw [c] at e
  linarith only [e,mul_le_mul_of_nonneg_right constant.le h]

end Dipolar.SecondQuarter
