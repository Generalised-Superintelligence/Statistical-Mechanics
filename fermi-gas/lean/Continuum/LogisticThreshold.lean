module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Log
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# The logistic distribution as a random threshold

Use a log odds transform of uniform measure. The first absolute moment
is at most two.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace Continuum.LogisticLaw

def logit (x : ℝ) := log x - log (1-x)
def unit : Measure ℝ := volume.restrict (Ioo 0 1)
def law := unit.map logit

theorem measurable : Measurable logit := by unfold logit; fun_prop

instance unit_probability : IsProbabilityMeasure unit where
  measure_univ := by simp [unit,volume_Ioo]

instance probability : IsProbabilityMeasure law where
  measure_univ := by rw [law,Measure.map_apply measurable MeasurableSet.univ,
    preimage_univ,measure_univ]

theorem inverse {x : ℝ} (h : x ∈ Ioo (0:ℝ) 1) : sigmoid (logit x) = x := by
  have a := h.1
  have b := sub_pos.mpr h.2
  rw [sigmoid_def,logit,neg_sub,exp_sub,exp_log b,exp_log a]
  field_simp
  ring

theorem mass (s : ℝ) : law.real (Ioi s) = sigmoid (-s) := by
  have e : (logit ⁻¹' Ioi s) ∩ Ioo 0 1 = Ioo (sigmoid s) 1 := by
    ext x
    have p := sigmoid_pos s
    have k (h : x ∈ Ioo (0:ℝ) 1) : s < logit x ↔ sigmoid s < x := by
      rw [← sigmoid_lt_iff,inverse h]
    simp only [mem_inter_iff,mem_preimage,mem_Ioi,mem_Ioo]
    grind
  rw [law,measureReal_def,Measure.map_apply measurable measurableSet_Ioi,
    unit,Measure.restrict_apply (measurable measurableSet_Ioi),e,Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (sigmoid_le_one _)),sigmoid_neg]

theorem moments : Integrable (fun x => |x|) law ∧ (∫ x, |x| ∂law) ≤ 2 := by
  have e : (∫ x, log x ∂unit) = -1 := by
    rw [unit,setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le zero_le_one,
      integral_log]
    simp
  have d : (∫ x, log (1-x) ∂unit) = -1 := by
    rw [unit,setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_left,integral_log]
    simp
  have a : Integrable log unit := by
    by_contra h
    rw [integral_undef h] at e
    norm_num at e
  have b : Integrable (fun x => log (1-x)) unit := by
    by_contra h
    rw [integral_undef h] at d
    norm_num at d
  have i : Integrable logit unit := a.sub b
  have g : Measurable (fun x : ℝ => |x|) := by fun_prop
  refine ⟨(integrable_map_measure g.aestronglyMeasurable measurable.aemeasurable).mpr i.abs,?_⟩
  rw [law,integral_map measurable.aemeasurable g.aestronglyMeasurable]
  refine (integral_mono_ae i.abs (a.neg.sub b) ?_).trans ?_
  · filter_upwards [show ∀ᵐ x ∂unit, x ∈ Ioo (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioo]
      with x hx
    have j := log_nonpos hx.1.le hx.2.le
    have k := log_nonpos (sub_nonneg.mpr hx.2.le) (sub_le_self 1 hx.1.le)
    change |log x-log (1-x)| ≤ -log x-log (1-x)
    grind
  · simp only [Pi.sub_apply]
    rw [integral_sub a.neg b]
    simp only [Pi.neg_apply,integral_neg,e,d]
    norm_num

def density (x : ℝ) := sigmoid x * (1-sigmoid x)

theorem positive (x : ℝ) : 0 ≤ density x :=
  mul_nonneg (sigmoid_nonneg _) (sub_nonneg.mpr (sigmoid_le_one _))

end Continuum.LogisticLaw
