module

public import Dipolar.CornerCore

/-!
# Monotonicity of the mixed part

Increasing one coordinate X = 1−cos θ decreases each finite Jacobi
product. The mixed difference of the two products is a product of
differences. This gives the required sign before the heat integral.
-/

@[expose] public section
noncomputable section
open Real Set Filter Topology MeasureTheory
open Dipolar.GaussianProduct Dipolar.GaussianTheta
open Dipolar.PlaneKernel (density_nn)
open Dipolar.SecondPolynomial (X)
open Dipolar.FourierSquare (dipole)
open Dipolar.TriangleSymbol (mixed)

namespace Dipolar.MixedOrder

variable {x y u v q : ℝ}

theorem finite (p : 0 < q) (t : q < 1) (e : X u ≤ X x) (n : ℕ) :
    raw q n x ≤ raw q n u := by
  have a : cos x ≤ cos u := by unfold X at e;linarith
  induction n with
  | zero => rw [raw_zero,raw_zero]
  | succ n ih =>
    rw [product_step p t,product_step p t]
    have g := factor_pos p n
    have r : 0 ≤ multiplier (factor q n) u := by
      rw [multiplier]
      nlinarith only [mul_le_mul_of_nonneg_left (neg_one_le_cos u) g.le,sq_nonneg (1-factor q n)]
    have l := finite_minimum p t n x
    exact mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left a (by positivity)))
      ih (l.1.trans l.2) r

theorem ordered (p : 0 < q) (t : q < 1) (e : X u ≤ X x) :
    theta q x ≤ theta q u :=
  le_of_tendsto_of_tendsto (converges p t x) (converges p t u)
    (Eventually.of_forall fun n => div_le_div_of_nonneg_right (finite p t e n) (central p n).le)

theorem increment (e : X u ≤ X x) (y : ℝ) :
    dipole u y - dipole u 0 ≤ dipole x y - dipole x 0 := by
  have t : 2*(dipole u y - dipole u 0) ≤ 2*(dipole x y - dipole x 0) := by
    rw [← FourierSquare.integrated,← FourierSquare.integrated]
    apply integral_mono_ae (FourierSquare.integrable _ _ _ _) (FourierSquare.integrable _ _ _ _)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    rw [FourierSquare.factorization hs,FourierSquare.factorization hs]
    have q := exp_pos (-s)
    have r := exp_lt_one_iff.mpr (neg_neg_of_pos hs)
    have z : X 0 ≤ X y := by rw [X,cos_zero,sub_self];exact (SecondPolynomial.range y).1
    apply mul_le_mul_of_nonneg_left _ (density_nn hs)
    linarith only [mul_nonneg (sub_nonneg.mpr (ordered q r e))
      (sub_nonneg.mpr (ordered q r z))]
  linarith

theorem first (e : X u ≤ X x) (y : ℝ) : mixed u y ≤ mixed x y := by
  unfold mixed
  linarith only [increment e y]

theorem swap (x y : ℝ) : mixed x y = mixed y x := by
  rw [mixed,mixed,FourierSquare.swap x y];ring

theorem both (e : X u ≤ X x) (j : X v ≤ X y) : mixed u v ≤ mixed x y := by
  apply le_trans (first e v)
  rw [swap x v,swap x y]
  exact first j x

end Dipolar.MixedOrder
