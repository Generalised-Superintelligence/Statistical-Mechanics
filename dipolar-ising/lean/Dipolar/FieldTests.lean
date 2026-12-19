module

public import Dipolar.FieldMoment
public import Dipolar.NodeWindow

/-!
# A quantitative version of the three clipped tests

The near test retains a multiple of the product of cosine drops.
Beyond the first contact in both coordinates a constant lower bound
suffices. Between the two regions there is no loss in the axial energy.
-/

@[expose] public section
noncomputable section
open Real Set Dipolar.Diagonal Dipolar.NodeComparison Dipolar.NodeWindow
open Dipolar.SecondPolynomial (X)
open Dipolar.StripeContact (mass)

namespace Dipolar.FieldTests

def extra (h : ℕ) := if h < 32 then (1:ℝ)/125 else 1/250

structure Strong (h : ℕ) : Prop where
  near : ∀ x ∈ Icc 0 (third h), ∀ y ∈ Icc 0 (first h),
    extra h * (mid h)^3 * (X x * X y) ≤ CornerRows.sum h x y (radial x y)
  side : ∀ y ∈ Icc 0 (first h),
    TriangleCap.axis h (TriangleLift.split h) y ≤ gain h (third h) y (radial (third h) y)
  high : let x := first h
         1/100 ≤ mid h * (gain h x x (radial x x) - 8*mass h)

variable {h : ℕ}

theorem positive (h : ℕ) : 0 < mid h := by unfold mid; positivity

theorem Strong.weak (a : Strong h) : Tests h := by
  have m := positive h
  refine ⟨fun x i y j => ?_,a.side,?_⟩
  · apply sub_nonneg.mp
    apply le_trans _ (a.near x i y j)
    have u := (SecondPolynomial.range x).1
    have v := (SecondPolynomial.range y).1
    have t : 0 < extra h := by unfold extra;split <;> norm_num
    positivity
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
      ((by norm_num : (0:ℝ) ≤ 1/100).trans a.high) m)

theorem Strong.test (a : Strong h) (w : 5 ≤ h) : CornerReduction.Test h :=
  NodeWindow.reduce w a.weak

end Dipolar.FieldTests
