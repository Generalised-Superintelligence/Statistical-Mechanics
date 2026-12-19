module

public import Dipolar.DiscreteSpins

/-!
# Removing the clipping of the neighbour field

On a plaquette any three weights in [1/4,3/4] balance the fourth.
Consequently clipping gives the correct sign. Its full cost after
undoing the clipping is at most the mean mismatch times sixteen.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open Dipolar.Stationary Dipolar.Neighbours Dipolar.FilterMoments Dipolar.DiscreteSpins
open Dipolar.Corners (east north)
open Dipolar.PlaneKernel (Site)

namespace Dipolar.Clipping

def weight (x : Config) := clip (n x) + 1/4
def clipped (x : Config) := weight x * spin 0 x
def charge (x : Config) :=
  mismatch x + mismatch (shift east x) + mismatch (shift north x) +
    mismatch (shift (east+north) x)

theorem weight_bounds (x : Config) : 1/4 ≤ weight x ∧ weight x ≤ 3/4 := by
  have a : (0:ℝ) ≤ clip (n x) := le_min (by norm_num) (le_max_left _ _)
  have b : clip (n x) ≤ 1/2 := min_le_left _ _
  unfold weight
  constructor <;> linarith

theorem balance {a b c d A B C F : ℝ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1)
    (u : 1/4 ≤ A ∧ A ≤ 3/4) (v : 1/4 ≤ B ∧ B ≤ 3/4)
    (w : 1/4 ≤ C ∧ C ≤ 3/4) (z : 1/4 ≤ F ∧ F ≤ 3/4) :
    0 ≤ (a-b-c+d)*(A*a-B*b-C*c+F*d) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> linarith

theorem positive (x : Config) : 0 ≤ D (spin 0) x * D clipped x :=
  balance (sign _ _) (sign _ _) (sign _ _) (sign _ _)
    (weight_bounds _) (weight_bounds _) (weight_bounds _) (weight_bounds _)

theorem error (x : Config) : |boosted x - clipped x| ≤ mismatch x := by
  have e : boosted x - clipped x = (n x - clip (n x)) * spin 0 x := by
    rw [boosted,clipped,weight,← field_point]
    ring
  have a : |spin 0 x| = 1 := by simpa [Real.norm_eq_abs] using spin_norm 0 x
  rw [e,abs_mul,a,mul_one]
  exact (bounds x).1

theorem triangle (a b c d : ℝ) : |a-b-c+d| ≤ |a|+|b|+|c|+|d| := by
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add (abs_sub _ _) le_rfl)) le_rfl)

theorem D_error (x : Config) : |D boosted x - D clipped x| ≤ charge x := by
  have h : D boosted x - D clipped x = D (fun y => boosted y - clipped y) x := by unfold D;ring
  rw [h,D,charge]
  exact (triangle _ _ _ _).trans (add_le_add (add_le_add
    (add_le_add (error _) (error _)) (error _)) (error _))

theorem D_bound (x : Config) : |D (spin 0) x| ≤ 4 := by
  have e (y) : |spin 0 y| = 1 := by simpa [Real.norm_eq_abs] using spin_norm 0 y
  rw [D]
  exact (triangle _ _ _ _).trans (by norm_num [e])

theorem pointwise (x : Config) : -(4 * charge x) ≤ tilt x := by
  have b := mul_le_mul (D_bound x) (D_error x) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at b
  unfold tilt
  linarith only [(abs_le.mp b).1,positive x]

variable {μ : Measure Config} [IsProbabilityMeasure μ]

theorem mean (inv : Invariant μ) : (∫ x, charge x ∂μ) = 4 * ∫ x, mismatch x ∂μ := by
  unfold charge
  rw [Corners.add,Corners.add,Corners.add,DiscreteSpins.translate inv,
    DiscreteSpins.translate inv,DiscreteSpins.translate inv] <;> first | ring1 | fun_prop

theorem loss (inv : Invariant μ) :
    -(16 * ∫ x, mismatch x ∂μ) ≤ ∫ x, tilt x ∂μ := by
  have h : (∫ x, -(4*charge x) ∂μ) ≤ ∫ x, tilt x ∂μ :=
    integral_mono (Corners.integrable (by unfold charge; fun_prop))
      (Corners.integrable contTilt) pointwise
  rw [integral_neg,integral_const_mul,mean inv] at h
  linarith only [h]

end Dipolar.Clipping
