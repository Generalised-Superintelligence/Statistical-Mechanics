module

public import Dipolar.AngularMeasure
public import Dipolar.AngularLimit
public import Dipolar.AngularEndpoint

/-!
# The contribution of a single interval
-/

@[expose] public section
noncomputable section
open Real Filter Topology
open Dipolar.GaussianProduct Dipolar.GaussianTheta
open Dipolar.SecondPolynomial (X)
open Dipolar.AngularTable
open Dipolar.AngularRounding Dipolar.AngularEvaluation Dipolar.AngularMeasure
open Dipolar.FourierSquare (difference dipole)
open Set MeasureTheory
namespace Dipolar.AngularArea

def weight (a : Jet) (t p : ℝ) := 2 * value a t / T * p
def height (i : ℕ) (t p : ℝ) :=
  2*((root (i+1):ℝ)/S) * (((alt (i+1):ℝ)/(N:ℝ)^100)^2 * derivative i L t * p)

variable {x y z t p s : ℝ} {i j : ℕ}

theorem nonnegative (i : ℕ) (h : 0 ≤ t) (hp : 0 ≤ p) : 0 ≤ height i t p := by
  have k := (AngularEvaluation.nonnegative i L h).2
  unfold height
  positivity

theorem rounding (i : ℕ) (h : 0 ≤ t) (hp : 0 ≤ p) :
    weight (row i) t p ≤ 1/((i:ℝ)+1) * height i t p := by
  have e := divide (times (root (i+1)*alt (i+1)^2*T) (stages i L).1)
    (B^L*S*N^200*(i+1)) h
  change value (row i) t * ((↑(B^L*S*N^200*(i+1):ℕ)):ℝ) ≤ _ at e
  rw [scale] at e
  push_cast at e
  have r := radix
  have n := mesh
  have d := size
  have k := target
  unfold weight height derivative
  field_simp
  linear_combination p*e

theorem point (g : 0 < i) (k : i+1 < N) (a : X z = X x + X y) (b : t = 5/4-X z) (h : 0 ≤ t)
    (m : s ∈ Ioc (cutoff (i+1)) (cutoff i)) :
    height i t (X x * X y) ≤ difference x y z 0 s := by
  obtain ⟨hs,l,r⟩ := endpoints g k m
  have p := exp_pos (-s)
  have v := exp_lt_one_iff.mpr (neg_neg_of_pos hs)
  have e := AngularEndpoint.quarter _ p r (frac_lt k)
  have d := AngularMeasure.bound (by omega) k.le m.1.le
  have w := mul_nonneg (SecondPolynomial.range x).1 (SecondPolynomial.range y).1
  have q := (AngularEvaluation.nonnegative i L h).2
  have f := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) e 2) q) w).trans (AngularLimit.gaussian p v l a b h)
  rw [FourierSquare.factorization hs]
  exact mul_le_mul d f (by positivity) (PlaneKernel.density_nn hs)

theorem subset (g : 0 < j) (k : j < N) : Ioc (cutoff j) (cutoff i) ⊆ Ioi (0:ℝ) :=
  fun _ m => (cutoff_pos g k).trans m.1

theorem cell (g : 0 < i) (k : i+1 < N) (a : X z = X x + X y) (b : t = 5/4-X z) (h : 0 ≤ t) :
    weight (row i) t (X x * X y) ≤
      ∫ s in Ioc (cutoff (i+1)) (cutoff i), difference x y z 0 s := by
  have w := mul_nonneg (SecondPolynomial.range x).1 (SecondPolynomial.range y).1
  have r := (FourierSquare.integrable x y z 0).mono_set (subset (i := i) (by omega) k)
  have f : (∫ _ in Ioc (cutoff (i+1)) (cutoff i), height i t (X x*X y)) ≤
      ∫ s in Ioc (cutoff (i+1)) (cutoff i), difference x y z 0 s := by
    refine integral_mono_ae (integrableOn_const (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top)) r ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    exact point g k a b h hs
  rw [setIntegral_const,Real.volume_real_Ioc,smul_eq_mul] at f
  exact (rounding i h w).trans
    ((mul_le_mul_of_nonneg_right ((width g).trans (le_max_left _ _)) (nonnegative i h w)).trans f)

end Dipolar.AngularArea
