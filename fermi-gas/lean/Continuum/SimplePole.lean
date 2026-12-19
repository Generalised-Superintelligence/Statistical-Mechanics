module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Removing the simple pole of a translated logistic kernel
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open Complex (I)
namespace Continuum.SimplePole

def line (x y : ℝ) : ℂ := x + y * I

@[simp] theorem re (x y : ℝ) : (line x y).re = x := by simp [line]

@[simp] theorem im (x y : ℝ) : (line x y).im = y := by simp [line]

theorem ne {x y w : ℝ} (h : y ≠ 0) : line x y ≠ (w : ℂ) := by
  intro e
  exact h (by simpa using congrArg Complex.im e)

def translated (w : ℝ) (z : ℂ) := Complex.exp (z-w)

theorem at_center (w : ℝ) : translated w w = 1 := by simp [translated]

theorem away {z : ℂ} {w : ℝ} (k : |z.im| < Real.pi) (n : z ≠ (w:ℂ)) :
    translated w z ≠ 1 := by
  intro e
  have j : |(z-w).im| < Real.pi := by simpa using k
  have d := Complex.exp_inj_of_neg_pi_lt_of_le_pi (abs_lt.mp j).1 (abs_lt.mp j).2.le
    (show -Real.pi < (0:ℂ).im by simpa using Real.pi_pos)
    (show (0:ℂ).im ≤ Real.pi by simpa using Real.pi_pos.le) (e.trans Complex.exp_zero.symm)
  exact n (sub_eq_zero.mp d)

def factor (w : ℝ) := dslope (translated w) (w:ℂ)

theorem one (w : ℝ) : factor w w = 1 := by
  have h : HasDerivAt (translated w) 1 (w:ℂ) := by
    unfold translated
    simpa using! ((hasDerivAt_id' (w:ℂ)).sub_const (w:ℂ)).cexp
  rw [factor,dslope_same,h.deriv]

theorem quotient {z : ℂ} {w : ℝ} (n : z ≠ (w:ℂ)) :
    factor w z = (translated w z-1)/(z-w) := by
  rw [factor,dslope_of_ne _ n,slope_def_field,at_center]

theorem nonzero {z : ℂ} (w : ℝ) (k : |z.im| < Real.pi) : factor w z ≠ 0 := by
  by_cases n : z = (w:ℂ)
  · rw [n,one]; exact one_ne_zero
  rw [quotient n]
  exact div_ne_zero (sub_ne_zero.mpr (away k n)) (sub_ne_zero.mpr n)

def regular (H : ℂ → ℂ) (w : ℝ) (z : ℂ) := -dslope (H / factor w) (w:ℂ) z

theorem analytic {z : ℂ} {H : ℂ → ℂ} (a : AnalyticAt ℂ H z)
    (w : ℝ) (k : |z.im| < Real.pi) : AnalyticAt ℂ (regular H w) z := by
  have e : AnalyticAt ℂ (translated w) z :=
    (analyticAt_id.sub analyticAt_const).cexp
  exact ((a.div (e.dslope (w:ℂ)) (nonzero w k)).dslope (w:ℂ)).neg

theorem split {z : ℂ} {w : ℝ} (H : ℂ → ℂ) (k : |z.im| < Real.pi) (n : z ≠ (w:ℂ)) :
    regular H w z = H z / (1 - translated w z) + H w / (z-w) := by
  rw [regular,dslope_of_ne _ n,slope_def_field,Pi.div_apply,Pi.div_apply,
    one,div_one,quotient n,← neg_sub (translated w z) 1]
  have a := sub_ne_zero.mpr (away k n)
  have b := sub_ne_zero.mpr n
  field_simp
  ring

end Continuum.SimplePole
