module

public import Lattice.WarmBilinear

@[expose] public section
noncomputable section

open MeasureTheory Set UnitAddTorus Real
open scoped Classical Lattice.Symbol Lattice.Angular ComplexConjugate RealInnerProductSpace
open Lattice.Symbol
namespace Lattice.WarmBilinear

variable {d : Type*} [Fintype d]

theorem pairing_bound (g h : UnitAddTorus d → ℝ) (k : d → ℤ) :
    |pairing g h k| ≤ ‖coeff g k‖ * ‖coeff h k‖ := by
  rw [pairing_conj]
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])

theorem mixed_summable {g h : UnitAddTorus d → ℝ}
    (gm : Summable (fun k => ‖Atoms.vec k‖ * ‖coeff g k‖^2))
    (hm : Summable (fun k => ‖Atoms.vec k‖ * ‖coeff h k‖^2))
    (u : EuclideanSpace ℝ d) :
    Summable (fun k => |⟪u, Atoms.vec k⟫| * |pairing g h k|) := by
  refine ((gm.add hm).mul_left (‖u‖ / 2)).of_nonneg_of_le (fun _ => by positivity) ?_
  intro k
  calc
    _ ≤ (‖u‖ * ‖Atoms.vec k‖) * (‖coeff g k‖ * ‖coeff h k‖) := by
      exact mul_le_mul (abs_real_inner_le_norm _ _) (pairing_bound g h k)
        (abs_nonneg _) (by positivity)
    _ ≤ (‖u‖ * ‖Atoms.vec k‖) * ((‖coeff g k‖^2 + ‖coeff h k‖^2) / 2) := by
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖coeff g k‖ - ‖coeff h k‖)])
        (by positivity)
    _ = _ := by ring

theorem mode_integrable (g h : UnitAddTorus d → ℝ) (u : EuclideanSpace ℝ d) (k : d → ℤ) :
    Integrable (mode g h u k) :=
  (Continuum.AbsoluteCosine.integrable _ 0).const_mul _

theorem mode_integral (g h : UnitAddTorus d → ℝ) (u : EuclideanSpace ℝ d) (k : d → ℤ) :
    (∫ t, mode g h u k t) = (1/2) * (|⟪u, Atoms.vec k⟫| * pairing g h k) := by
  unfold mode
  rw [integral_const_mul, Continuum.AbsoluteCosine.formula]
  ring

theorem mode_norm_integral (g h : UnitAddTorus d → ℝ) (u : EuclideanSpace ℝ d) (k : d → ℤ) :
    (∫ t, ‖mode g h u k t‖) = (1/2) * (|⟪u, Atoms.vec k⟫| * |pairing g h k|) := by
  simp_rw [mode, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    abs_of_nonneg (Continuum.AbsoluteCosine.nonneg _ _ _)]
  rw [integral_const_mul, Continuum.AbsoluteCosine.formula]
  ring

theorem mode_norm_summable {g h : UnitAddTorus d → ℝ}
    (gm : Summable (fun k => ‖Atoms.vec k‖ * ‖coeff g k‖^2))
    (hm : Summable (fun k => ‖Atoms.vec k‖ * ‖coeff h k‖^2))
    (u : EuclideanSpace ℝ d) :
    Summable (fun k => ∫ t, ‖mode g h u k t‖) := by
  simp_rw [mode_norm_integral]
  exact (mixed_summable gm hm u).mul_left (1/2)

theorem integrable {g h : UnitAddTorus d → ℝ} (hg : Continuous g) (hh : Continuous h)
    (gm : Summable (fun k => ‖Atoms.vec k‖ * ‖coeff g k‖^2))
    (hm : Summable (fun k => ‖Atoms.vec k‖ * ‖coeff h k‖^2))
    (u : EuclideanSpace ℝ d) : Integrable (density g h u) := by
  have he : density g h u = fun t => ∑' k, mode g h u k t :=
    funext fun t => (pointwise hg hh u t).tsum_eq.symm
  have hm_int (k : d → ℤ) : Integrable (mode g h u k) := mode_integrable _ _ _ _
  have hs := mode_norm_summable gm hm u
  rw [he]
  refine ⟨AEStronglyMeasurable.tsum (fun k => (hm_int k).1), ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  calc
    _ ≤ ∫⁻ t, ∑' k, ‖mode g h u k t‖ₑ := by
      apply lintegral_mono
      intro t
      have hs' : Summable (fun k => ‖mode g h u k t‖) := (pointwise hg hh u t).summable.norm
      simp only [← ofReal_norm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs']
      exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hs')
    _ = ∑' k, ∫⁻ t, ‖mode g h u k t‖ₑ := lintegral_tsum (fun k => (hm_int k).1.eNorm)
    _ = ENNReal.ofReal (∑' k, ∫ t, ‖mode g h u k t‖) := by
      have e (k : d → ℤ) : (∫⁻ t, ‖mode g h u k t‖ₑ) =
          ENNReal.ofReal (∫ t, ‖mode g h u k t‖) :=
        lintegral_coe_eq_integral (fun t => ‖mode g h u k t‖₊) (hm_int k).norm
      simp_rw [e]
      exact (ENNReal.ofReal_tsum_of_nonneg
        (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hs).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- The singular angular difference form equals its exact bilinear Fourier
first moment. This holds under the square-weighted first moments of both
functions, and absolute summability of the mixed series follows from them. -/
theorem formula {g h : UnitAddTorus d → ℝ} (hg : Continuous g) (hh : Continuous h)
    (gm : Summable (fun k => ‖Atoms.vec k‖ * ‖coeff g k‖^2))
    (hm : Summable (fun k => ‖Atoms.vec k‖ * ‖coeff h k‖^2))
    (u : EuclideanSpace ℝ d) :
    (∫ t, density g h u t) = (1/2) * ∑' k, |⟪u, Atoms.vec k⟫| * (coeff g k * coeff h (-k)).re := by
  have he : density g h u = fun t => ∑' k, mode g h u k t :=
    funext fun t => (pointwise hg hh u t).tsum_eq.symm
  rw [he, ← integral_tsum_of_summable_integral_norm
    (mode_integrable g h u) (mode_norm_summable gm hm u)]
  simp_rw [mode_integral, pairing, tsum_mul_left]

theorem square_moment_of_absolute {g : UnitAddTorus d → ℝ}
    (hm : Summable fun k => (1+‖Atoms.vec k‖) * ‖coeff g k‖) :
    Summable fun k => ‖Atoms.vec k‖ * ‖coeff g k‖^2 := by
  let C := ∑' k, (1+‖Atoms.vec k‖) * ‖coeff g k‖
  have hc : 0 ≤ C := tsum_nonneg (fun _ => by positivity)
  have bound (k : d → ℤ) : ‖coeff g k‖ ≤ C := by
    calc
      _ = 1 * ‖coeff g k‖ := (one_mul _).symm
      _ ≤ (1+‖Atoms.vec k‖) * ‖coeff g k‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)
      _ ≤ _ := hm.le_tsum k (fun _ _ => by positivity)
  refine (hm.mul_left C).of_nonneg_of_le (fun _ => by positivity) ?_
  intro k
  calc
    _ ≤ ‖Atoms.vec k‖ * (C * ‖coeff g k‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (bound k) (norm_nonneg _)
    _ ≤ C * ((1+‖Atoms.vec k‖) * ‖coeff g k‖) := by
      nlinarith [mul_nonneg hc (norm_nonneg (coeff g k))]

end Lattice.WarmBilinear
