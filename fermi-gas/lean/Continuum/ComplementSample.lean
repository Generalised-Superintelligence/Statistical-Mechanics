module

public import Continuum.IntervalMirror

/-!
# Complementary occupation in a localized resolvent sample

The change from a real parameter v to -v exchanges a positive
contraction with its complement. The two shifted operators differ
by a scalar, and the inverse identity persists under every trace weight.
-/

@[expose] public section
noncomputable section

open MeasureTheory ContinuousLinearMap InnerProductSpace Set
open scoped ComplexConjugate InnerProductSpace Classical
open Continuum.Band (Window Dom)
open Continuum.PencilBound (Effect)
open Continuum.ResolventPath (res)
open Continuum.SignedDuality (weightOf)

namespace Continuum.ComplementSample

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem effect_complement {T : H →L[ℂ] H} (h : Effect T) : Effect (1-T) := by
  intro x
  have he : GramSeries.quad (1-T) x = ‖x‖^2 - GramSeries.quad T x := by
    rw [GramSeries.quad,sub_apply,inner_sub_right,Complex.sub_re,← GramSeries.quad,
      ← GramSeries.quad,PencilBound.identity]
  rw [he]
  exact ⟨sub_nonneg.mpr (h x).2,sub_le_self _ (h x).1⟩

/-- Complementary shifted operators differ by the scalar exp(-v). -/
theorem factor (T : H →L[ℂ] H) (v : ℝ) :
    1 + (Real.exp (-v) - 1) • (1-T) =
      Real.exp (-v) • (1 + (Real.exp v - 1) • T) := by
  have h : Real.exp (-v) * Real.exp v = 1 := by
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  rw [smul_sub,smul_add,smul_smul,show Real.exp (-v) * (Real.exp v - 1) = 1 - Real.exp (-v)
    by rw [mul_sub,h,mul_one]]
  simp only [sub_smul,one_smul]
  abel

variable [CompleteSpace H]

/-- The scaled resolvent of the complement equals the original resolvent. -/
theorem complementary_resolvent (T : H →L[ℂ] H) (h : Effect T) (v : ℝ) :
    Real.exp (-v) • res ((Real.exp (-v)-1) • (1-T)) =
      res ((Real.exp v-1) • T) := by
  let A := 1 + (Real.exp v-1) • T
  let B := 1 + (Real.exp (-v)-1) • (1-T)
  have hu : IsUnit A := PencilBound.invertible h (by linarith [Real.exp_pos v])
  have hv : IsUnit B := PencilBound.invertible (effect_complement h)
    (by linarith [Real.exp_pos (-v)])
  have hk : A * (Real.exp (-v) • Ring.inverse B) = 1 := by
    rw [mul_smul_comm, ← smul_mul_assoc, ← factor T v]
    exact Ring.mul_inverse_cancel B hv
  have hj := congrArg (fun S => Ring.inverse A * S) hk
  rw [← mul_assoc, Ring.inverse_mul_cancel A hu, one_mul,mul_one] at hj
  exact hj

/-- The complementary identity is inherited by the localized Fourier
trace weight. -/
theorem identity (Γ X : Window ℝ) (T : Dom Γ →L[ℂ] Dom Γ)
    (h : Effect T) (v : ℝ) :
    (1 + (Real.exp (-v)-1)) • weightOf X Γ (res ((Real.exp (-v)-1) • (1-T))) =
      weightOf X Γ (res ((Real.exp v-1) • T)) := by
  rw [show 1 + (Real.exp (-v)-1) = Real.exp (-v) by ring,
    ← map_smul_of_tower (weightOf X Γ) (Real.exp (-v))]
  exact congrArg (weightOf X Γ) (complementary_resolvent T h v)

/-- Multiplying by the resolvent turns the occupation contribution into
an affine combination of the identity and the resolvent. -/
theorem scaled_occupation (T : H →L[ℂ] H) (h : Effect T) {z : ℝ}
    (hz : -1 < z) :
    z • (T * res (z • T)) = 1 - res (z • T) := by
  have hU := PencilBound.invertible h hz
  have hh := Ring.mul_inverse_cancel (1+z • T) hU
  change (1+z • T) * res (z • T) = 1 at hh
  rw [add_mul,one_mul,smul_mul_assoc] at hh
  exact (eq_sub_iff_add_eq).mpr (by rwa [add_comm])

/-- A pole-free scaled expression for the difference of the modified
occupation and the bare operator, valid at z=0 as well. -/
theorem scaled_difference (T : H →L[ℂ] H) (h : Effect T) {z : ℝ}
    (hz : -1 < z) :
    z • (((1+z) • T) * res (z • T) - T) =
      (1+z) • (1 - res (z • T)) - z • T := by
  rw [smul_sub,smul_mul_assoc,smul_comm z (1+z),scaled_occupation T h hz]

theorem occupation_difference (T : H →L[ℂ] H) (h : Effect T) {z : ℝ}
    (hz : -1 < z) (hn : z ≠ 0) :
    ((1+z) • T) * res (z • T) - T =
      ((1+z)/z) • (1 - res (z • T)) - T := by
  have hh := congrArg (fun S : H →L[ℂ] H => z⁻¹ • S) (scaled_difference T h hz)
  simp only [smul_sub,smul_smul,inv_mul_cancel₀ hn,one_smul] at hh
  rw [mul_comm z⁻¹,← div_eq_mul_inv] at hh
  simpa only [smul_sub] using hh

#print axioms complementary_resolvent
#print axioms identity
#print axioms scaled_difference
#print axioms occupation_difference

end Continuum.ComplementSample
