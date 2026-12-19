module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Substitution for the logarithmic integral on a positive ray
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace Continuum.LogChord

def coordinate (x : ℝ) : ℝ := (exp (2*x)-1)⁻¹

def slope (x : ℝ) : ℝ := -(2 * exp (2*x) / (exp (2*x)-1)^2)

theorem denominator {x : ℝ} (p : 0 < x) : 0 < exp (2*x)-1 := by
  have h : 1 < exp (2*x) := one_lt_exp_iff.mpr (by linarith)
  exact sub_pos.mpr h

theorem positive {x : ℝ} (p : 0 < x) : 0 < coordinate x :=
  inv_pos.mpr (denominator p)

theorem inverse (x : ℝ) : log (1 + 1 / coordinate x) = 2*x := by
  rw [coordinate, one_div, inv_inv, show 1+(exp (2*x)-1) = exp (2*x) by ring, log_exp]

theorem image : coordinate '' Ioi (0:ℝ) = Ioi (0:ℝ) := by
  ext t
  constructor
  · rintro ⟨x,p,rfl⟩
    exact positive p
  · intro p
    have pt : 0 < t := p
    have q : 1 < 1 + t⁻¹ := by linarith [inv_pos.mpr pt]
    refine ⟨log (1+t⁻¹)/2, div_pos (log_pos q) (by norm_num), ?_⟩
    rw [coordinate, show 2*(log (1+t⁻¹)/2) = log (1+t⁻¹) by ring,
      exp_log (by linarith : 0 < 1+t⁻¹)]
    simp

theorem injective : InjOn coordinate (Ioi (0:ℝ)) := by
  intro x _ y _ h
  have e := congrArg (fun t => log (1 + 1/t)) h
  rw [inverse,inverse] at e
  linarith

theorem jacobian (x : ℝ) (p : x ∈ Ioi (0:ℝ)) :
    HasDerivWithinAt coordinate (slope x) (Ioi 0) x := by
  have d : HasDerivAt (fun u : ℝ => 2*u) 2 x := by
    simpa using (hasDerivAt_id' x).const_mul 2
  have e := ((hasDerivAt_exp (2*x)).comp x d).sub_const 1
  have r := e.inv (denominator p).ne'
  change HasDerivAt coordinate (-(exp (2*x)*2) / (exp (2*x)-1)^2) x at r
  have j : -(exp (2*x)*2) / (exp (2*x)-1)^2 = slope x := by
    unfold slope
    ring
  rw [j] at r
  exact r.hasDerivWithinAt

theorem sinh_positive {x : ℝ} (p : 0 < x) : 0 < sinh x := by
  rw [sinh_eq]
  exact div_pos (sub_pos.mpr (exp_lt_exp.mpr (by linarith))) (by norm_num)

theorem jacobian_abs (x : ℝ) (p : 0 < x) :
    |slope x| = 1/(2 * sinh x ^ 2) := by
  have hp : exp x ≠ 0 := (exp_pos x).ne'
  have hs : sinh x ≠ 0 := (sinh_positive p).ne'
  have e : exp (2*x) = exp x ^ 2 := by
    rw [show 2*x = x+x by ring, exp_add, pow_two]
  have h : exp (2*x)-1 = 2 * exp x * sinh x := by
    rw [e, sinh_eq, exp_neg]
    field_simp
  rw [slope, abs_neg, abs_of_pos (div_pos (by positivity) (pow_pos (denominator p) 2)),
    h,e]
  field_simp

theorem substitution (f : ℝ → ℝ) :
    2 * (∫ t in Ioi (0:ℝ), f (log (1 + 1/t))) =
      ∫ x in Ioi (0:ℝ), f (2*x) / sinh x ^ 2 := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi jacobian
    injective (fun t => f (log (1 + 1/t)))
  rw [image] at h
  simp only [smul_eq_mul, inverse] at h
  rw [h, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x p => ?_)
  rw [jacobian_abs x p]
  have hs : sinh x ≠ 0 := (sinh_positive p).ne'
  field_simp

end Continuum.LogChord
