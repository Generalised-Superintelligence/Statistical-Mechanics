module

public import Continuum.ChordSquare
public import Continuum.OffBandLogProduct

/-!
# The square integral is absolutely convergent

The sine cancels one power of the separation and the phase increment
is Lipschitz in its logarithmic argument. The existing integrable
divided-difference majorant supplies the absolute convergence needed
for the square-to-boundary transformation.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open Continuum.OffBandLog (ell band)
open Continuum.ChordPhase (phase)

namespace Continuum.ChordSquare

theorem measurable_integrand (v R : ℝ) :
    Measurable (Function.uncurry (integrand v R)) := by
  unfold Function.uncurry integrand phase ell
  fun_prop

theorem domination (v R p q : ℝ) :
    |integrand v R p q| ≤ 2 * |v| * |R| * |(ell p - ell q)/(p-q)| := by
  by_cases h : p = q
  · rw [h,diagonal]
    simp
  have hp : 0 < |p-q| := abs_pos.mpr (sub_ne_zero.mpr h)
  have hs : |Real.sin (R*(p-q))| ≤ |R| * |p-q| := by
    exact (Real.abs_sin_le_abs.trans_eq (abs_mul ..))
  have hf := ChordPhase.increment v 0 (ell p - ell q)
  rw [zero_add,show phase v 0 = 0 by simp [phase],sub_zero] at hf
  rw [integrand,abs_mul,abs_div,abs_of_nonneg (sq_nonneg (p-q))]
  calc
    _ ≤ (|R| * |p-q| / (p-q)^2) * (2 * |v| * |ell p-ell q|) := by
      apply mul_le_mul (div_le_div_of_nonneg_right hs (sq_nonneg _)) hf (abs_nonneg _)
      positivity
    _ = 2 * |v| * |R| * |(ell p-ell q)/(p-q)| := by
      rw [abs_div,← sq_abs (p-q)]
      field_simp [hp.ne']

theorem integrable (v R : ℝ) :
    Integrable (Function.uncurry (integrand v R))
      ((volume.restrict band).prod (volume.restrict band)) := by
  refine (OffBandLog.integrable_divided.abs.const_mul (2 * |v| * |R|)).mono'
    (measurable_integrand v R).aestronglyMeasurable ?_
  exact ae_of_all _ (fun p => by
    change ‖integrand v R p.1 p.2‖ ≤ _
    rw [Real.norm_eq_abs]
    exact domination v R p.1 p.2)

/-- The exact square-to-boundary change of variables requires no
additional integrability assumption. -/
theorem formula_unconditional (v R : ℝ) :
    (1 / Real.pi^2) *
      (∫ p in band, ∫ q in band,
        Real.sin (R * (p-q)) / (p-q)^2 * phase v (ell p - ell q)) =
      IntervalOscillation.boundary v R := formula v R (integrable v R)

#print axioms integrable
#print axioms formula_unconditional

end Continuum.ChordSquare
