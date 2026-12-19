module

public import Continuum.HalfPhase
public import Continuum.OffBandLogIntegral
public import Continuum.OffBandLogProduct

/-!
# Fubini bounds for the exterior form
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped ComplexConjugate
open Continuum.Band (Dom)
open Continuum.RoundWindow (reference)
open Continuum.HalfPhase (μ square Test)
open Continuum.OffBandLog (band ell divided kernel)
namespace Continuum.OffBandForm

local notation "Γ" => (reference ℝ)
abbrev ν := volume.restrict (Γ).regionᶜ
abbrev Triple := (ℝ × ℝ) × ℝ

def realKernel (a : Triple) := kernel a.1.1 a.1.2 a.2

def joint (f g : Dom Γ) (a : Triple) : ℂ :=
  (realKernel a : ℂ) * (conj (f a.1.1) * g a.1.2)

theorem pairs_ae : ∀ᵐ pq ∂square, pq.1 ∈ band ∧ pq.2 ∈ band ∧ pq.1 ≠ pq.2 := by
  have h : ∀ᵐ p ∂μ, p ∈ band := by
    change ∀ᵐ p ∂volume.restrict (reference ℝ).region, p ∈ band
    rw [HalfPhase.region]
    exact ae_restrict_mem OffBandLog.measurable_band
  have j : ∀ᵐ pq ∂square, pq ∈ band ×ˢ band := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem
      (OffBandLog.measurable_band.prod OffBandLog.measurable_band)).mpr
    filter_upwards [h] with p hp
    filter_upwards [h] with q hq
    exact ⟨hp,hq⟩
  have d : ∀ᵐ pq ∂square, pq.1 ≠ pq.2 := by
    apply (Measure.ae_prod_iff_ae_ae
      ((measurableSet_eq_fun measurable_fst measurable_snd).compl)).mpr
    exact ae_of_all _ fun p => by simp [ae_iff]
  filter_upwards [j,d] with pq hp hd
  exact ⟨hp.1,hp.2,hd⟩

theorem nonnegative {p q x : ℝ} (hp : p ∈ band) (hq : q ∈ band) (hx : x ∈ bandᶜ) :
    0 ≤ kernel p q x := by
  rw [OffBandLog.exterior] at hx
  unfold kernel
  rcases hx with a|b
  · exact div_nonneg zero_le_one (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (a.trans hp.1.le)) (sub_nonpos.mpr (a.trans hq.1.le)))
  · exact div_nonneg zero_le_one (mul_nonneg
      (sub_nonneg.mpr (hp.2.le.trans b)) (sub_nonneg.mpr (hq.2.le.trans b)))

theorem norm_row {p q : ℝ} (hp : p ∈ band) (hq : q ∈ band) (d : p ≠ q) :
    (∫ x, ‖kernel p q x‖ ∂ν) = divided p q := by
  change (∫ x in (reference ℝ).regionᶜ, ‖kernel p q x‖) = divided p q
  rw [HalfPhase.region]
  refine (setIntegral_congr_fun OffBandLog.measurable_band.compl fun x h => ?_).trans
    (OffBandLog.integral_kernel hp hq d)
  rw [Real.norm_eq_abs,abs_of_nonneg (nonnegative hp hq h)]
  rfl

theorem measurable_realKernel : Measurable realKernel := by
  unfold realKernel kernel
  fun_prop

theorem real_integrable : Integrable realKernel (square.prod ν) := by
  refine (integrable_prod_iff measurable_realKernel.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [pairs_ae] with pq h
    change IntegrableOn (kernel pq.1 pq.2) (reference ℝ).regionᶜ
    rw [HalfPhase.region]
    exact OffBandLog.integrable_kernel h.1 h.2.1 h.2.2
  have v : Integrable (fun pq : ℝ × ℝ => divided pq.1 pq.2) square := by
    change Integrable _ ((volume.restrict (reference ℝ).region).prod
      (volume.restrict (reference ℝ).region))
    rw [HalfPhase.region]
    exact OffBandLog.integrable_divided
  refine v.congr ?_
  filter_upwards [pairs_ae] with pq h
  exact (norm_row h.1 h.2.1 h.2.2).symm

theorem left_preserving :
    QuasiMeasurePreserving (fun a : Triple => a.1.1) (square.prod ν) μ :=
  Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst

theorem right_preserving :
    QuasiMeasurePreserving (fun a : Triple => a.1.2) (square.prod ν) μ :=
  Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_fst

theorem joint_measurable (f g : Dom Γ) :
    AEStronglyMeasurable (joint f g) (square.prod ν) := by
  have m := Complex.continuous_conj.comp_aestronglyMeasurable
    ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving left_preserving)
  have n := (Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving right_preserving
  have k : AEStronglyMeasurable (fun a : Triple => (realKernel a : ℂ)) (square.prod ν) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
    measurable_realKernel.aestronglyMeasurable
  exact k.mul (m.mul n)

theorem joint_integrable {f g : Dom Γ} (hf : Test f) (hg : Test g) :
    Integrable (joint f g) (square.prod ν) := by
  obtain ⟨K,hK,u⟩ := hf
  obtain ⟨L,hL,v⟩ := hg
  refine ((real_integrable.norm).const_mul (K*L)).mono' (joint_measurable f g) ?_
  filter_upwards [left_preserving.ae u,right_preserving.ae v] with a ha hb
  simp only [joint,norm_mul,Complex.norm_real,RCLike.norm_conj]
  rw [mul_comm (K*L)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul ha hb (norm_nonneg _) hK) (norm_nonneg _)

end Continuum.OffBandForm
