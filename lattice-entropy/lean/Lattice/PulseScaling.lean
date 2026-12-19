module

public import Lattice.PulseConstant

/-!
# Scaling the excess at an arbitrary normal speed
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Real
open scoped Classical ContDiff
open Lattice.PulseKernel (edge jump value remainder)
open Lattice.Pulse (decay)
open Lattice.PulseBounds (Model)
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Lattice.PulseLine (phi mass mass_nonneg)
open Lattice.PulseIntegral (total density majorant dominate)
namespace Lattice.PulseScaling

variable {F G : ℝ → ℝ → ℝ} {x s w q K α : ℝ}
variable {a M : ℝ}

theorem density_zero (F : ℝ → ℝ → ℝ) (x : ℝ) : density F 0 x = phi F x / x^2 := by
  simp [density,PulseIntegral.residual]

theorem rescale (h : Model F 0 q K) (a x : ℝ) :
    phi F (a*x)/x^2 = a^2 * density F 0 (a*x) := by
  by_cases e : a = 0
  · simp [e,PulseLine.zero h]
  rw [density_zero,mul_pow,← mul_div_assoc,mul_div_mul_left _ _ (pow_ne_zero 2 e)]

theorem bound (h : Model F 0 q K) (ha : |a| ≤ M) (x : ℝ) :
    |phi F (a*x)/x^2| ≤ majorant (2*K*mass q) M x := by
  have m := (abs_nonneg a).trans ha
  have k := h.nonneg
  have n := mass_nonneg q
  apply dominate (by positivity) m
  · simpa [PulseIntegral.residual] using PulseIntegral.global_bound h (a*x)
  intro hx
  have i : |a*x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right ha (abs_nonneg x)).trans hx
  refine (PulseLine.small h i).trans ?_
  rw [mul_pow,← mul_assoc]
  have p : a^2 ≤ M^2 := by simpa using pow_le_pow_left₀ (abs_nonneg a) ha 2
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg x)
  nlinarith [mul_le_mul_of_nonneg_left p (mul_nonneg k n),mul_nonneg (mul_nonneg k n) (sq_nonneg M)]

theorem integrable (h : Model F 0 q K) (a : ℝ) :
    Integrable fun x : ℝ => phi F (a*x)/x^2 := by
  simp_rw [rescale h]
  by_cases e : a = 0
  · simp [e]
  exact ((integrable_comp_mul_left_iff (density F 0) e).mpr
    (PulseIntegral.integrable h)).const_mul _

theorem integrate (h : Model F 0 q K) (a : ℝ) :
    (∫ x : ℝ, phi F (a*x)/x^2) = 2*|a| * total F 0 := by
  simp_rw [rescale h]
  rw [integral_const_mul,Measure.integral_comp_mul_left,smul_eq_mul,
    PulseIntegral.both h,abs_inv,← sq_abs a]
  by_cases e : a = 0
  · simp [e]
  field_simp [abs_ne_zero.mpr e]

#print axioms integrate

end Lattice.PulseScaling
