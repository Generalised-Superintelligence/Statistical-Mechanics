module

public import Lattice.WarmJensen
public import Lattice.ShiftTraceMean

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology UnitAddTorus
open scoped Classical
open Lattice.Symbol Lattice.Crystal Lattice.ConvexSample Lattice.Rescale

namespace Lattice.WarmMeanApprox

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ} {D : Set (d → ℝ)}

def normalizedMean (ha : Occupation a) (bd : Bornology.IsBounded D) (L : ℝ) (f : ℝ → ℝ) : ℝ :=
  areaInv d L * ShiftTrace.mean (SiteTrace.excess ha f) (sites bd L)

/-- Continuity only on the occupation's interval is enough for the
composed symbol to be integrable. -/
theorem integrable_on_range (ha : Occupation a) {u v : ℝ} (h : ∀ t, a t ∈ Icc u v)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc u v)) : Integrable (fun t ↦ f (a t)) := by
  let g (t : UnitAddTorus d) : Icc u v := ⟨a t, h t⟩
  have hg : Measurable g := ha.meas.subtype_mk
  have hc : Continuous ((Icc u v).domRestrict f) := continuousOn_iff_continuous_domRestrict.mp hf
  have hm : Measurable (fun t ↦ f (a t)) := hc.measurable.comp hg
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact (integrable_const C).mono' hm.aestronglyMeasurable (ae_of_all _ fun t ↦ hC (a t) (h t))

theorem mean_add (ha : Occupation a) (op : IsOpen D) (bd : Bornology.IsBounded D)
    {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ} (hf : Integrable (fun t ↦ f (a t)))
    (hg : Integrable (fun t ↦ g (a t))) :
    normalizedMean ha bd L (fun x ↦ f x+g x) = normalizedMean ha bd L f + normalizedMean ha bd L g := by
  unfold normalizedMean ShiftTrace.mean
  simp_rw [fun E ↦ SiteTrace.excess_add ha f g E hf hg]
  rw [integral_add (ShiftTrace.sites_integrable op bd hL (SiteTrace.excess ha f))
    (ShiftTrace.sites_integrable op bd hL (SiteTrace.excess ha g))]
  ring

theorem mean_sub (ha : Occupation a) (op : IsOpen D) (bd : Bornology.IsBounded D)
    {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ} (hf : Integrable (fun t ↦ f (a t)))
    (hg : Integrable (fun t ↦ g (a t))) :
    normalizedMean ha bd L (fun x ↦ f x-g x) = normalizedMean ha bd L f - normalizedMean ha bd L g := by
  unfold normalizedMean ShiftTrace.mean
  simp_rw [fun E ↦ SiteTrace.excess_sub ha f g E hf hg]
  rw [integral_sub (ShiftTrace.sites_integrable op bd hL (SiteTrace.excess ha f))
    (ShiftTrace.sites_integrable op bd hL (SiteTrace.excess ha g))]
  ring

theorem mean_const_mul (ha : Occupation a) (bd : Bornology.IsBounded D) (L c : ℝ)
    (f : ℝ → ℝ) :
    normalizedMean ha bd L (fun x ↦ c*f x) = c * normalizedMean ha bd L f := by
  unfold normalizedMean ShiftTrace.mean
  simp_rw [fun E ↦ SiteTrace.excess_smul ha c f E, integral_const_mul]
  ring

theorem mean_add_continuousOn (ha : Occupation a) (op : IsOpen D) (bd : Bornology.IsBounded D)
    {L : ℝ} (hL : 0 < L) {u v : ℝ} (h : ∀ t, a t ∈ Icc u v)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc u v)) (hg : ContinuousOn g (Icc u v)) :
    normalizedMean ha bd L (fun x ↦ f x+g x) = normalizedMean ha bd L f + normalizedMean ha bd L g :=
  mean_add ha op bd hL (integrable_on_range ha h hf) (integrable_on_range ha h hg)

theorem mean_sub_continuousOn (ha : Occupation a) (op : IsOpen D) (bd : Bornology.IsBounded D)
    {L : ℝ} (hL : 0 < L) {u v : ℝ} (h : ∀ t, a t ∈ Icc u v)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc u v)) (hg : ContinuousOn g (Icc u v)) :
    normalizedMean ha bd L (fun x ↦ f x-g x) = normalizedMean ha bd L f - normalizedMean ha bd L g :=
  mean_sub ha op bd hL (integrable_on_range ha h hf) (integrable_on_range ha h hg)

/-- A Taylor remainder on the occupation interval controls the entire
area-normalized shift mean by the normalized variance mean. -/
theorem mean_bound (ha : Occupation a) (op : IsOpen D) (bd : Bornology.IsBounded D)
    {L : ℝ} (hL : 0 < L) {f df : ℝ → ℝ} {u v ε : ℝ}
    (h : ∀ t, a t ∈ Icc u v) (hf : Integrable (fun t ↦ f (a t)))
    (ht : WarmJensen.TaylorBound f df u v ε) :
    |normalizedMean ha bd L f| ≤ ε * normalizedMean ha bd L LayerTransfer.variance := by
  let E := sites bd L
  have hq := ShiftTrace.sites_integrable op bd hL (SiteTrace.excess ha f)
  have hv := ShiftTrace.sites_integrable op bd hL (SiteTrace.excess ha LayerTransfer.variance)
  have hb (θ : d → ℝ) : |SiteTrace.excess ha f (E θ)| ≤ ε * SiteTrace.excess ha LayerTransfer.variance (E θ) :=
    WarmJensen.trace_bound_integrable ha (E θ) h hf ht
  have harea : 0 ≤ areaInv d L := by unfold areaInv; positivity
  have hmean : |ShiftTrace.mean (SiteTrace.excess ha f) E| ≤
      ε * ShiftTrace.mean (SiteTrace.excess ha LayerTransfer.variance) E := by
    unfold ShiftTrace.mean
    calc
      _ ≤ ∫ θ in unitCell, |SiteTrace.excess ha f (E θ)| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume.restrict unitCell)
          (fun θ ↦ SiteTrace.excess ha f (E θ))
      _ ≤ ∫ θ in unitCell, ε * SiteTrace.excess ha LayerTransfer.variance (E θ) :=
        integral_mono hq.abs (hv.const_mul ε) hb
      _ = _ := by rw [integral_const_mul]
  unfold normalizedMean
  rw [abs_mul, abs_of_nonneg harea]
  exact (mul_le_mul_of_nonneg_left hmean harea).trans_eq (by ring)

end Lattice.WarmMeanApprox
