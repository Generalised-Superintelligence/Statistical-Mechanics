module

public import Continuum.ThresholdSpectrum

/-!
# The squared increment of a survival function

For each pair of thresholds the product of the signed increments is
the indicator of the intersection of two intervals of the same length.
All endpoint conventions are kept explicit, including in the atomic case.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
open Continuum.ThresholdSpectrum
namespace Continuum.ThresholdOverlap

variable (m : Measure ℝ) [IsProbabilityMeasure m]

def step (δ s u : ℝ) := if s < δ*u then (1 : ℝ) else 0

def survival (δ s : ℝ) := ∫ u, step δ s u ∂m

def joint (δ h s : ℝ) (z : ℝ × ℝ) :=
  (step δ s z.1 - step δ (s+h) z.1) * (step δ s z.2 - step δ (s+h) z.2)

theorem limits (δ s u : ℝ) : step δ s u ∈ Icc (0:ℝ) 1 := by
  unfold step
  split <;> simp

theorem bounded (δ s : ℝ) : Integrable (step δ s) m := by
  apply Cosine.bounded (K := 1)
  · unfold step
    exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
      measurable_const measurable_const
  intro u
  rw [abs_of_nonneg (limits _ _ _).1]
  exact (limits _ _ _).2

theorem range (δ s : ℝ) : survival m δ s ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun u => (limits _ _ _).1),?_⟩
  simpa [survival] using integral_mono (bounded m δ s) (integrable_const (1:ℝ))
    (fun u => (limits _ _ u).2)

theorem monotone (δ : ℝ) : Antitone (survival m δ) := by
  intro a b l
  exact integral_mono (bounded m _ _) (bounded m _ _) fun u => by unfold step; grind

theorem factor (δ h s : ℝ) :
    (survival m δ s - survival m δ (s+h))^2 = ∫ z, joint δ h s z ∂m.prod m := by
  unfold survival joint
  rw [integral_prod_mul (fun u => step δ s u - step δ (s+h) u)
    (fun u => step δ s u - step δ (s+h) u),integral_sub (bounded m _ _) (bounded m _ _),sq]

def interval (δ h : ℝ) (z : ℝ × ℝ) :=
  Ico (max (δ*z.1) (δ*z.2) - max h 0) (min (δ*z.1) (δ*z.2) - min h 0)

theorem intersection (δ h : ℝ) (z : ℝ × ℝ) (s : ℝ) :
    joint δ h s z = (interval δ h z).indicator (1 : ℝ → ℝ) s := by
  simp only [joint,step,interval,Set.indicator,Pi.one_apply,mem_Ico]
  grind

theorem length (δ h : ℝ) (z : ℝ × ℝ) :
    (∫ s, joint δ h s z) = overlap h (δ*(z.1-z.2)) := by
  simp_rw [intersection]
  rw [interval,integral_indicator_one measurableSet_Ico,Real.volume_real_Ico,overlap,mul_sub]
  grind

theorem integrable (δ h : ℝ) :
    Integrable (Function.uncurry (joint δ h)) (volume.prod (m.prod m)) := by
  have w : Measurable (Function.uncurry (joint δ h)) := by
    unfold Function.uncurry joint step
    repeat' first | apply Measurable.mul | apply Measurable.sub | apply Measurable.ite |
      apply measurableSet_lt | fun_prop
  refine (integrable_prod_iff' w.aestronglyMeasurable).mpr ⟨ae_of_all _ fun z => ?_,?_⟩
  · simp only [Function.uncurry,intersection,interval]
    exact (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
  have p (z : ℝ × ℝ) (s : ℝ) : ‖joint δ h s z‖ = joint δ h s z := by
    rw [intersection,Real.norm_eq_abs]
    apply abs_of_nonneg
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  simp only [Function.uncurry,p,length]
  refine Cosine.bounded (K := |h|) (by unfold overlap; fun_prop) ?_
  intro z
  unfold overlap
  grind

theorem dual (δ h : ℝ) :
    (∫ s, (survival m δ s - survival m δ (s+h))^2) =
      RayFormula.gap (fun t => window m (δ*t)) h := by
  simp_rw [factor]
  rw [integral_integral_swap (integrable m δ h),gap]
  exact integral_congr_ae (ae_of_all _ (length δ h))

theorem finite (δ h : ℝ) :
    Integrable (fun s => (survival m δ s - survival m δ (s+h))^2) := by
  simp_rw [factor]
  exact (integrable m δ h).integral_prod_left

end Continuum.ThresholdOverlap
