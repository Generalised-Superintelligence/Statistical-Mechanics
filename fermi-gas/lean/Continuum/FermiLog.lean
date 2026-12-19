module

public import Continuum.LogisticTransform
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Analyticity, reflection and decay of the logarithmic Fermi function
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open Complex (I)
open Continuum.SimplePole
namespace Continuum.FermiLog

def soft (z : ℂ) := Complex.log (1 + Complex.exp z)

def fill (z : ℂ) := Complex.exp z / (1 + Complex.exp z)

variable {z : ℂ}

theorem positive (h : |z.im| < Real.pi/2) : 1 < (1+Complex.exp z).re := by
  rw [Complex.add_re,Complex.one_re,Complex.exp_re]
  exact lt_add_of_pos_right 1 (mul_pos (Real.exp_pos _)
    (Real.cos_pos_of_mem_Ioo (abs_lt.mp h)))

theorem nonzero (h : |z.im| < Real.pi/2) : 1+Complex.exp z ≠ 0 := by
  intro e
  have w := positive h
  rw [e,Complex.zero_re] at w
  exact not_lt_of_ge zero_le_one w

theorem floor (h : |z.im| < Real.pi/2) : 1 ≤ ‖1+Complex.exp z‖ :=
  (positive h).le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))

theorem analytic (h : |z.im| < Real.pi/2) : AnalyticAt ℂ soft z :=
  (analyticAt_const.add analyticAt_id.cexp).clog
    (Complex.mem_slitPlane_iff.mpr (Or.inl (zero_lt_one.trans (positive h))))

theorem analytic_fill (h : |z.im| < Real.pi/2) : AnalyticAt ℂ fill z :=
  analyticAt_id.cexp.div (analyticAt_const.add analyticAt_id.cexp) (nonzero h)

theorem argument (h : |z.im| < Real.pi/2) : |(soft z).im| ≤ Real.pi/2 := by
  rw [soft,Complex.log_im]
  exact Complex.abs_arg_le_pi_div_two_iff.mpr (zero_le_one.trans (positive h).le)

theorem reflect (h : |z.im| < Real.pi/2) : soft (-z) = soft z - z := by
  have l : |(soft z - z).im| < Real.pi := by
    rw [Complex.sub_im]
    exact (abs_sub ..).trans_lt (by linarith [argument h])
  have e : Complex.exp (soft z-z) = 1+Complex.exp (-z) := by
    rw [Complex.exp_sub,soft,Complex.exp_log (nonzero h),Complex.exp_neg,
      add_div,one_div,div_self (Complex.exp_ne_zero _),add_comm]
  exact (congrArg Complex.log e.symm).trans
    (Complex.log_exp (abs_lt.mp l).1 (abs_lt.mp l).2.le)

theorem complement (h : |z.im| < Real.pi/2) : fill (-z) = 1 - fill z := by
  rw [fill,fill,Complex.exp_neg]
  have j := nonzero h
  have e := Complex.exp_ne_zero z
  rw [show 1+(Complex.exp z)⁻¹ = (1+Complex.exp z)/Complex.exp z by
    rw [add_div,one_div,div_self e,add_comm],div_div_eq_mul_div,inv_mul_cancel₀ e]
  field_simp
  rw [add_sub_cancel_right]

theorem bound (h : |z.im| < Real.pi/2) :
    ‖soft z‖ ≤ (2+Real.pi)*Real.exp z.re := by
  rw [← Complex.norm_exp]
  by_cases a : ‖Complex.exp z‖ ≤ 1/2
  · exact (Complex.norm_log_one_add_half_le_self a).trans
      (mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos]) (norm_nonneg _))
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have l : |(soft z).re| ≤ ‖Complex.exp z‖ := by
    rw [soft,Complex.log_re,abs_of_nonneg (Real.log_nonneg (floor h))]
    have r := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le (floor h))
    have k := norm_add_le (1:ℂ) (Complex.exp z)
    rw [norm_one] at k
    linarith
  nlinarith [argument h,Real.pi_pos]

theorem bound_fill (h : |z.im| < Real.pi/2) : ‖fill z‖ ≤ Real.exp z.re := by
  rw [fill,norm_div,Complex.norm_exp]
  exact div_le_self (Real.exp_nonneg _) (floor h)

theorem tail (h : |z.im| < Real.pi/2) (k : z.re ≤ 0) :
    ‖soft z - z * fill z‖ ≤ (4+2*Real.pi)*Real.exp (z.re/2) := by
  have p := Real.pi_pos
  have g := Real.exp_pos z.re
  have w : ‖z‖ ≤ -z.re+Real.pi/2 := by
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    rw [abs_of_nonpos k]
    exact add_le_add le_rfl h.le
  have s : (2+Real.pi) + ‖z‖ ≤ (4+2*Real.pi)*Real.exp (-(z.re/2)) := by
    have e : 1 ≤ Real.exp (-(z.re/2)) := Real.one_le_exp (by linarith)
    nlinarith [Real.add_one_le_exp (-(z.re/2))]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul]
  refine (add_le_add (bound h) (mul_le_mul_of_nonneg_left (bound_fill h)
    (norm_nonneg _))).trans ?_
  rw [← add_mul]
  apply le_trans (mul_le_mul_of_nonneg_right s g.le)
  rw [mul_assoc,← Real.exp_add,show -(z.re/2)+z.re=z.re/2 by ring]

end Continuum.FermiLog
