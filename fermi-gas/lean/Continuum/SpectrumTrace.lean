module

public import Continuum.SpectrumCount

/-!
# The counting formula for trace differences, with endpoint singularities
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open Continuum.EndpointShift (Tails)
open Continuum.ShiftIntegral (coefficient)
open Continuum.RealResolvent (price test)
open Continuum.LogResolvent (ell)
open Continuum.LevelCount (mark count)
open Continuum.SpectrumCount (domain density Light)
namespace Continuum.SpectrumTrace

structure Test (f : ℝ → ℝ) : Prop where
  zero : f 0 = 0
  continuous : ContinuousOn f (Icc (0:ℝ) 1)
  derivative : ∀ t ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ f t

variable {ι : Type*} {e : ι → ℝ} {q : ℝ}
variable {f : ℝ → ℝ}

def Finite (e : ι → ℝ) (f : ℝ → ℝ) :=
  Integrable (fun t => Complex.ofReal (deriv f t) * density e t) domain

theorem real (h : Finite e f) :
    Integrable (fun t => deriv f t * count e t) domain := by
  unfold Finite density at h
  simp_rw [← Complex.ofReal_mul] at h
  exact h.re

theorem large (s : Summable e) (i : ι) {t : ℝ} (k : t ∈ Ioo (0:ℝ) (e i)) :
    1 ≤ count e t := by
  rw [LevelCount.finite s k.1]
  have h : i ∈ LevelCount.above s k.1 := (LevelCount.mem i).mpr k.2
  exact_mod_cast Finset.card_pos.mpr ⟨i,h⟩

theorem step (s : Summable e) (v : ∀ i, e i ∈ Icc (0:ℝ) 1)
    (p : Test f) (h : Finite e f) (i : ι) :
    (∫ t, deriv f t * mark (e i) t ∂domain) = f (e i) := by
  have k : Ioo 0 (e i) ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo le_rfl (v i).2
  have g : IntegrableOn (deriv f) (Ioo 0 (e i)) := by
    have w : IntegrableOn (fun t => deriv f t * count e t) (Ioo 0 (e i)) :=
      IntegrableOn.mono_set (real h) k
    refine Integrable.mono w (measurable_deriv f).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t l
    rw [norm_mul,Real.norm_of_nonneg (LevelCount.nonneg ..)]
    exact le_mul_of_one_le_right (norm_nonneg _) (large s i l)
  have d : IntervalIntegrable (deriv f) volume 0 (e i) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (v i).1).mpr
      ((integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mp g)
  have j := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (v i).1
    (p.continuous.mono (Icc_subset_Icc le_rfl (v i).2))
    (fun t l => (p.derivative t (k l)).hasDerivAt) d
  rw [intervalIntegral.integral_of_le (v i).1,integral_Ioc_eq_integral_Ioo,p.zero,sub_zero] at j
  have w (t : ℝ) : deriv f t * mark (e i) t = (Ioo 0 (e i)).indicator (deriv f) t := by
    by_cases a : t ∈ Ioo 0 (e i) <;> simp [mark,a]
  simp_rw [w]
  rw [integral_indicator measurableSet_Ioo,domain,Measure.restrict_restrict_of_subset k]
  exact j

theorem sum (s : Summable e) (v : ∀ i, e i ∈ Icc (0:ℝ) 1)
    (p : Test f) (h : Finite e f) :
    HasSum (fun i => f (e i)) (∫ t, deriv f t * count e t ∂domain) := by
  let _ := s.countable_support.to_subtype
  have l : Function.support (fun i => f (e i)) ⊆ Function.support e := by
    intro i z n
    apply z
    change f (e i) = 0
    rw [n,p.zero]
  apply (hasSum_subtype_iff_of_support_subset l).mp
  let b := fun (i : Function.support e) t => ‖deriv f t‖ * mark (e i) t
  let F := fun (i : Function.support e) t => deriv f t * mark (e i) t
  have m (i : Function.support e) : Measurable (F i) :=
    (measurable_deriv f).mul (measurable_const.indicator measurableSet_Ioo)
  have a (i : Function.support e) (t : ℝ) : ‖F i t‖ ≤ b i t := by
    unfold F b
    rw [norm_mul,Real.norm_of_nonneg
      (show 0 ≤ mark (e i) t from indicator_nonneg (fun _ _ => zero_le_one) _)]
  have c : Integrable (fun t => ∑' i, b i t) domain := by
    refine (real h).norm.congr (ae_of_all _ fun t => ?_)
    change ‖deriv f t * count e t‖ = ∑' i, b i t
    rw [norm_mul,Real.norm_of_nonneg (LevelCount.nonneg ..)]
    exact ((SpectrumCount.expansion s t).mul_left _).tsum_eq.symm
  have w := hasSum_integral_of_dominated_convergence (F := F) (μ := domain)
    (f := fun t => deriv f t * count e t) b (fun i => (m i).aestronglyMeasurable)
    (fun i => ae_of_all _ (a i))
    (ae_of_all _ (fun t => ((SpectrumCount.expansion s t).mul_left ‖deriv f t‖).summable))
    c (ae_of_all _ (fun t => (SpectrumCount.expansion s t).mul_left _))
  exact w.congr_fun (fun i => (step s v p h i).symm)

theorem evaluate (s : Summable e) (v : ∀ i, e i ∈ Icc (0:ℝ) 1)
    (p : Test f) (h : Finite e f) :
    coefficient domain (density e) f = Complex.ofReal (∑' i, f (e i)) := by
  rw [(sum s v p h).tsum_eq]
  simp only [coefficient,density,← Complex.ofReal_mul,integral_complex_ofReal]

end Continuum.SpectrumTrace
