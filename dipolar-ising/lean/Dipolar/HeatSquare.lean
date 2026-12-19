module

public import Dipolar.HeatCoefficients

/-!
# Simultaneous lower bounds for a finite square of modes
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
open Dipolar.PlaneKernel (Site radiusSq interaction)
open Dipolar.HeatRetained (kernel kept)
open Dipolar.MixedBudget (Weights)
open Dipolar.HeatCoefficients (radial square exactWeight weight discount)
open Dipolar.HeatDifference (initial)
namespace Dipolar.HeatSquare

def term (x y : ℝ) (j i : ℕ) (t : ℝ) :=
  2 * radial (i+1) (j+1) t * (drop (i+1) x * drop (j+1) y)
def block (x y : ℝ) (N : ℕ) (t : ℝ) :=
  ∑ j ∈ range N, ∑ i ∈ range N, term x y j i t

variable {t T : ℝ}

theorem factor (x y t : ℝ) (N : ℕ) :
    block x y N t = density t / 2 * (2 * initial t x N) * (2 * initial t y N) := by
  unfold block initial
  rw [mul_sum  -- vertical sum
    (s:=range N) (f:=fun j => g t (↑(j+1:ℕ)) * drop (j+1) y)]
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum,mul_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [term,HeatCoefficients.product]
  ring

theorem minorant (a : 0 < t) (x y : ℝ) (N : ℕ) : block x y N t ≤ kernel x y t := by
  obtain ⟨_,e⟩ := HeatDifference.portion a x N
  obtain ⟨p,f⟩ := HeatDifference.portion a y N
  rw [factor,kernel]
  have j := div_nonneg (density_nn a) (by norm_num : (0:ℝ) ≤ 2)
  exact mul_le_mul (mul_le_mul_of_nonneg_left e j) f (by positivity)
    (mul_nonneg j (HeatDifference.sign a _))

theorem portion (a : 0 ≤ T) (x y : ℝ) (j i : ℕ) : IntegrableOn (term x y j i) (Ioi T) :=
  (((HeatCoefficients.finite (Nat.succ_pos i) (j+1)).mono_set
    (Set.Ioi_subset_Ioi a)).const_mul 2).mul_const _

theorem row (a : 0 ≤ T) (x y : ℝ) (j N : ℕ) :
    IntegrableOn (fun t => ∑ i ∈ range N, term x y j i t) (Ioi T) :=
  integrable_finsetSum _ (fun i _ => portion a x y j i)

theorem finite (a : 0 ≤ T) (x y : ℝ) (N : ℕ) :
    IntegrableOn (block x y N) (Ioi T) :=
  integrable_finsetSum _ (fun j _ => row a x y j N)

theorem compare (a : 0 < T) (x y : ℝ) (N : ℕ) :
    MixedBudget.symbol (square T N) x y ≤ kept T x y := by
  apply le_trans _ (setIntegral_mono_on (finite a.le x y N)
    ((HeatRetained.finite x y).mono_set (Set.Ioi_subset_Ioi a.le)) measurableSet_Ioi
    (fun t e => minorant (a.trans e) x y N))
  simp only [MixedBudget.symbol,MixedBudget.total,square,zero_mul,zero_add,block]
  rw [integral_finsetSum _ (fun j _ => row a.le x y j N)]
  refine sum_le_sum fun j _ => ?_
  rw [integral_finsetSum _ (fun i _ => portion a.le x y j i)]
  refine sum_le_sum fun i _ => ?_
  unfold term
  rw [integral_mul_const,integral_const_mul]
  exact mul_le_mul_of_nonneg_right (HeatCoefficients.covered a (Nat.succ_pos i) (j+1))
    (mul_nonneg (sub_nonneg.mpr (cos_le_one _)) (sub_nonneg.mpr (cos_le_one _)))

end Dipolar.HeatSquare
