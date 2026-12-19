module

public import Continuum.ChordProfile
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Averaging the oscillatory endpoint integral over the radius
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology Real
open scoped Classical
open Continuum.ChordPhase Continuum.ChordProfile
namespace Continuum.IntervalOscillation

/-- Two endpoint contributions in rescaled momentum coordinates. -/
def boundary (v R : ℝ) :=
  2 / π^2 * ∫ t in Ioi 0, sin (R*t) / t * profile v t

variable {R t : ℝ}

theorem joint (v : ℝ) (p : 0 < R) :
    Integrable (fun x : ℝ × ℝ => sin (x.1 * R * x.2) / x.2 * profile v x.2)
      ((volume.restrict (Ioc 1 2)).prod (volume.restrict (Ioi 0))) := by
  have m : Measurable (fun x : ℝ × ℝ => sin (x.1 * R * x.2) / x.2 * profile v x.2) :=
    Measurable.mul (by fun_prop) ((profile_measurable v).comp measurable_snd)
  have a : IntegrableOn (fun _ => 2*R) (Ioc (1:ℝ) 2) := integrableOn_const measure_Ioc_lt_top.ne
  refine (a.mul_prod (profile_integrable v).abs).mono' m.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (s := Ioc (1:ℝ) 2) (μ := volume) measurableSet_Ioc),
    Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (s := Ioi (0:ℝ)) (μ := volume) measurableSet_Ioi)] with x h k
  change x.1 ∈ Ioc (1:ℝ) 2 at h
  change 0 < x.2 at k
  have u := zero_lt_one.trans h.1
  rw [Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos k]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [div_le_iff₀ k]
  refine abs_sin_le_abs.trans ?_
  rw [abs_of_pos (by positivity : 0 < x.1 * R * x.2)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.2 p.le) k.le

theorem average (v : ℝ) (p : 0 < R) :
    (∫ u in Ioc (1:ℝ) 2, boundary v (u*R)) = averaged v R := by
  have q := integral_comp_mul_left_Ioi'
    (fun t => CosineAverage.kernel t * profile v (t/R)) 0 p
  rw [mul_zero,smul_eq_mul] at q
  rw [averaged,← q,← integral_const_mul]
  unfold boundary
  rw [integral_const_mul,integral_integral_swap
    (f := fun u t => sin (u*R*t) / t * profile v t) (joint v p)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t h
  change 0 < t at h
  simp only [mul_assoc (a := _) (b := R) (c := t)]
  rw [integral_mul_const,integral_div,← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),
    intervalIntegral.integral_comp_mul_right sin (mul_pos p h).ne',integral_sin,one_mul,
    smul_eq_mul,mul_comm R t,mul_div_cancel_right₀ _ p.ne',CosineAverage.kernel]
  field_simp

theorem estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v R : ℝ), 0 < R →
      |(∫ u in Ioc (1:ℝ) 2, boundary v (u*R)) - correction v| ≤
        C * (1 + |v| + v^2) / √R := by
  obtain ⟨C,c,h⟩ := ChordProfile.estimate
  refine ⟨C,c,?_⟩
  intro v R p
  rw [average v p]
  exact h v R p

end Continuum.IntervalOscillation
