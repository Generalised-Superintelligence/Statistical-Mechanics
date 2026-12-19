module

public import Continuum.EdgeCancellation

/-!
# A survival formula for a signed first moment

Subtract the survival function of a point mass at zero before
integrating. This works for arbitrary thresholds with a first moment.
-/

@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory Set
open scoped BigOperators
namespace Continuum.TailMoment

def delta (p t : ℝ) : ℝ := (if p < t then (1:ℝ) else 0) - (if p < 0 then 1 else 0)

theorem right {t : ℝ} (h : 0 ≤ t) :
    (fun p => delta p t) = (Ico 0 t).indicator 1 := by
  funext p
  simp only [delta, Set.indicator, Pi.one_apply,mem_Ico]
  grind

theorem left {t : ℝ} (h : t ≤ 0) :
    (fun p => delta p t) = -(Ico t 0).indicator 1 := by
  funext p
  simp only [delta, Set.indicator,Pi.neg_apply, Pi.one_apply,mem_Ico]
  grind

theorem line (t : ℝ) :
    Integrable (fun p => delta p t) ∧ (∫ p, delta p t) = t ∧
      (∫ p, ‖delta p t‖) = |t| := by
  have e (a b : ℝ) : Integrable ((Ico a b).indicator (1 : ℝ → ℝ)) := by
    exact (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
  have k (a b p : ℝ) :
      ‖(Ico a b).indicator (1 : ℝ → ℝ) p‖ = (Ico a b).indicator (1 : ℝ → ℝ) p := by
    simp only [Set.indicator,Pi.one_apply]
    split <;> simp
  rcases le_total 0 t with h|h
  · have s := congrFun (right h)
    simp_rw [s,k,integral_indicator_one measurableSet_Ico,Real.volume_real_Ico,sub_zero,
      max_eq_left h, abs_of_nonneg h]
    exact ⟨e _ _, trivial,trivial⟩
  have s := congrFun (left h)
  simp_rw [s,Pi.neg_apply,norm_neg,k,integral_neg,integral_indicator_one measurableSet_Ico,
    Real.volume_real_Ico,zero_sub,max_eq_left (neg_nonneg.mpr h),neg_neg,abs_of_nonpos h]
  exact ⟨(e _ _).neg,trivial,trivial⟩

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (X : Ω → ℝ)

theorem joint (m : Measurable X) (i : Integrable X μ) :
    Integrable (fun z : ℝ × Ω => delta z.1 (X z.2)) (volume.prod μ) := by
  have e : Measurable (fun z : ℝ × Ω => delta z.1 (X z.2)) := by
    unfold delta
    repeat' first | apply Measurable.sub | apply Measurable.ite | apply measurableSet_lt | fun_prop
  exact (integrable_prod_iff' e.aestronglyMeasurable).mpr ⟨ae_of_all _ fun t => (line (X t)).1,
    i.abs.congr (ae_of_all _ fun t => (line (X t)).2.2.symm)⟩

def centered (p : ℝ) := μ.real {t | p < X t} - if p < 0 then (1:ℝ) else 0

theorem inner (m : Measurable X) (p : ℝ) :
    centered μ X p = ∫ t, delta p (X t) ∂μ := by
  have k : MeasurableSet {t | p < X t} := measurableSet_lt measurable_const m
  have e (t : Ω) : delta p (X t) =
      {v | p < X v}.indicator (1 : Ω → ℝ) t - if p < 0 then (1:ℝ) else 0 := by
    simp [delta,Set.indicator]
  simp_rw [e]
  have u : Integrable ({t | p < X t}.indicator (1 : Ω → ℝ)) μ := (integrable_const (1:ℝ)).indicator k
  rw [integral_sub u (integrable_const _),
    integral_indicator_one k,integral_const,probReal_univ,one_smul,centered]

theorem first (m : Measurable X) (i : Integrable X μ) :
    Integrable (centered μ X) ∧ (∫ p, centered μ X p) = ∫ t, X t ∂μ := by
  rw [funext (inner μ X m)]
  refine ⟨(joint μ X m i).integral_prod_left,?_⟩
  rw [integral_integral_swap (joint μ X m i)]
  exact integral_congr_ae (ae_of_all _ fun _ => (line _).2.1)

end Continuum.TailMoment
