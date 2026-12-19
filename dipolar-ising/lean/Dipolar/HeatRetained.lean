module

public import Dipolar.HeatDifference

/-!
# Splitting the mixed Fourier symbol at a positive heat time
-/

@[expose] public section
noncomputable section
open Real Filter Topology Finset
open Dipolar.GaussianProduct Dipolar.GaussianTheta
open Dipolar.GaussianDual (g total)
open MeasureTheory
open Dipolar.SecondPolynomial (X)
open Dipolar.StripeContact (drop)
open Dipolar.PlaneKernel (density density_nn)
open Dipolar.TriangleSymbol (mixed)
open Set (Ioi Ioc)
open Dipolar.HeatDifference (D)
open Dipolar.FourierSquare (difference dipole)
namespace Dipolar.HeatRetained

def kernel (x y t : ℝ) := density t / 2 * D t x * D t y
def kept (T x y : ℝ) := ∫ t in Ioi T, kernel x y t
def low (T x y : ℝ) := ∫ t in Ioc 0 T, kernel x y t

variable {x y u v T t : ℝ}

theorem measure (t : ℝ) : density t = 2 * √t / √π := by
  rw [PlaneKernel.density,PlaneKernel.gamma,show (3:ℝ)/2-1 = 1/2 by norm_num,
    show (3:ℝ)/2 = 1/2+1 by norm_num,Gamma_add_one (by norm_num),Gamma_one_half_eq,
    ← sqrt_eq_rpow]
  field_simp

theorem expression (a : 0 < t) (x y : ℝ) : kernel x y t =
    (difference x y x 0 t - difference y 0 0 0 t)/2 := by
  rw [kernel,D,D,FourierSquare.factorization a,FourierSquare.factorization a]
  ring

theorem finite (x y : ℝ) : IntegrableOn (kernel x y) (Ioi 0) := by
  have z := ((FourierSquare.integrable x y x 0).sub
    (FourierSquare.integrable y 0 0 0)).div_const 2
  apply z.congr
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t a
  exact (expression a x y).symm

theorem integral (x y : ℝ) : (∫ t in Ioi 0, kernel x y t) = mixed x y := by
  have e := setIntegral_congr_fun (μ:=volume) measurableSet_Ioi
    (f:=kernel x y) (g:=fun t => (difference x y x 0 t - difference y 0 0 0 t)/2)
    (fun t a => expression a x y)
  rw [e,integral_div,integral_sub (FourierSquare.integrable x y x 0)
    (FourierSquare.integrable y 0 0 0),FourierSquare.integrated,FourierSquare.integrated,mixed]
  ring

theorem split {f : ℝ → ℝ} (a : 0 ≤ T) (e : IntegrableOn f (Ioi 0)) :
    (∫ t in Ioi 0, f t) = (∫ t in Ioc 0 T, f t) + ∫ t in Ioi T, f t := by
  rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (e.mono_set Set.Ioc_subset_Ioi_self) (e.mono_set (Set.Ioi_subset_Ioi a)),
    Set.Ioc_union_Ioi_eq_Ioi a]

theorem decompose (a : 0 ≤ T) (x y : ℝ) : mixed x y = low T x y + kept T x y := by
  rw [← integral,split a (finite x y)];rfl

theorem monotone (p : X u ≤ X x) (q : X v ≤ X y) (T : ℝ) :
    low T u v ≤ low T x y := by
  refine setIntegral_mono_on ((finite u v).mono_set Set.Ioc_subset_Ioi_self)
    ((finite x y).mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc ?_
  intro t e
  have a := e.1
  exact mul_le_mul (mul_le_mul_of_nonneg_left (HeatDifference.monotone a p)
      (div_nonneg (density_nn a) (by norm_num))) (HeatDifference.monotone a q)
    (HeatDifference.sign a v) (mul_nonneg (div_nonneg (density_nn a) (by norm_num)) (HeatDifference.sign a x))

theorem recovery (a : 0 ≤ T) (p : X u ≤ X x) (q : X v ≤ X y) :
    kept T x y - kept T u v ≤ mixed x y - mixed u v := by
  rw [decompose a x y,decompose a u v]
  linarith only [monotone p q T]

theorem rpow (a : 0 < t) :
    t ^ (-(5/2:ℝ)) = 1/(t^2*√t) ∧ t ^ (-(3/2:ℝ)) = 1/(t*√t) := by
  rw [Real.rpow_neg a.le,Real.rpow_neg a.le,
    show (5/2:ℝ) = (2:ℕ)+1/2 by norm_num,show (3/2:ℝ) = 1+1/2 by norm_num,
    Real.rpow_add a,Real.rpow_add a,Real.rpow_natCast,Real.rpow_one,← Real.sqrt_eq_rpow]
  simp

theorem point (a : 0 < t) (x y : ℝ) :
    kernel x y t ≤ t ^ (-(5/2:ℝ)) * (√π/16 * (x^2*y^2)) := by
  have c := mul_le_mul (HeatDifference.ceiling a x) (HeatDifference.ceiling a y)
    (mul_nonneg (by positivity) (HeatDifference.sign a y)) (by positivity)
  have u : (t*√t*D t x)*(t*√t*D t y) = t^3 * D t x * D t y := by
    linear_combination (t^2 * D t x * D t y) * Real.sq_sqrt a.le
  rw [u] at c
  rw [kernel,measure,(rpow a).1]
  field_simp
  rw [Real.sq_sqrt a.le]
  linarith only [c]

theorem ceiling (a : 0 < T) (x y : ℝ) :
    kept T x y ≤ √π/(24*T*√T) * (x^2*y^2) := by
  have b := integrableOn_Ioi_rpow_of_lt (by norm_num : -(5/2:ℝ)< -1) a
  have k := setIntegral_mono_on ((finite x y).mono_set (Set.Ioi_subset_Ioi a.le))
    (b.mul_const (√π/16*(x^2*y^2))) measurableSet_Ioi (fun t e => point (a.trans e) x y)
  rw [integral_mul_const,integral_Ioi_rpow_of_lt (by norm_num) a,
    show -(5/2:ℝ)+1 = -(3/2:ℝ) by norm_num,(rpow a).2] at k
  refine k.trans (le_of_eq ?_)
  field_simp
  ring

end Dipolar.HeatRetained
