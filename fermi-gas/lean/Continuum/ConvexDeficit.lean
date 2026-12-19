module

public import Continuum.ShortChords

/-!
# A quantitative area integral from convex sections

The small-distance error is supported on the short sections. The
homothety bound therefore gives the quadratic remainder directly for
section lengths, with a constant depending on a single interior chord.
-/

public section
open MeasureTheory Set
open Continuum.Chords Continuum.RayDeficit Continuum.ShortChords

namespace Continuum.ConvexDeficit

theorem quadratic_error {ι : Type*} [MeasurableSpace ι] (μ : Measure ι)
    [IsFiniteMeasure μ] {ℓ : ι → ℝ} (hm : Measurable ℓ)
    (hn : ∀ᵐ i ∂μ, 0 ≤ ℓ i) {C t : ℝ} (ht : 0 < t)
    (htail : μ.real {i | ℓ i < t} ≤ C * t) :
    |deficit μ ℓ t - t * μ.real univ| ≤ C * t ^ 2 := by
  let S := {i | ℓ i < t}
  have hs : MeasurableSet S := measurableSet_lt hm measurable_const
  have hi : Integrable (fun i => min t (ℓ i)) μ := by
    refine (integrable_const t).mono' (measurable_const.min hm).aestronglyMeasurable ?_
    filter_upwards [hn] with i h
    rw [Real.norm_of_nonneg (le_min ht.le h)]
    exact min_le_left _ _
  have eq : t * μ.real univ = ∫ _ : ι, t ∂μ := by rw [integral_const,smul_eq_mul,mul_comm]
  rw [eq, deficit, ← integral_sub hi (integrable_const _), ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ i, S.indicator (fun _ => t) i ∂μ := by
      refine norm_integral_le_of_norm_le ((integrable_const t).indicator hs) ?_
      filter_upwards [hn] with i h
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (min_le_left _ _))]
      by_cases hi : ℓ i < t
      · rw [indicator_of_mem (show i ∈ S from hi), min_eq_right hi.le]
        linarith
      · rw [indicator_of_notMem (show i ∉ S from hi), min_eq_left (le_of_not_gt hi)]
        simp
    _ = μ.real S * t := by rw [integral_indicator_const t hs, smul_eq_mul]
    _ ≤ (C * t) * t := mul_le_mul_of_nonneg_right htail ht.le
    _ = _ := by ring

theorem integral_error {ι : Type*} [MeasurableSpace ι] (μ : Measure ι)
    [IsFiniteMeasure μ] {ℓ : ι → ℝ} (hm : Measurable ℓ)
    (hn : ∀ᵐ i ∂μ, 0 ≤ ℓ i) {C M L : ℝ} (hb : ∀ᵐ i ∂μ, ℓ i ≤ M)
    (htail : ∀ t > 0, μ.real {i | ℓ i < t} ≤ C * t) (hL : 1 ≤ L) :
    |(∫ t in Ioi (1/L), deficit μ ℓ t / t^2) - μ.real univ * Real.log L
       - finitePart (deficit μ ℓ) (μ.real univ)| ≤ C / L := by
  have joint : Measurable (fun p : ℝ × ι => min p.1 (ℓ p.2)) :=
    measurable_fst.min (hm.comp measurable_snd)
  refine scaled_cutoff_error (deficit := deficit μ ℓ) (slope := μ.real univ) (C := C) (joint.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
    (B := μ.real univ * M) ?_ (fun t ht => quadratic_error μ hm hn ht.1 (htail t ht.1)) hL
  intro t ht
  rw [← Real.norm_eq_abs, ← smul_eq_mul, ← integral_const]
  refine norm_integral_le_of_norm_le (integrable_const M) ?_
  filter_upwards [hn,hb] with i h b
  rw [Real.norm_of_nonneg (le_min ht.le h)]
  exact (min_le_right _ _).trans b

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The length is the Lebesgue measure of the section. Neither a
short-chord estimate nor a quadratic tangent estimate is assumed. -/
theorem section_error (μ : Measure V) [μ.IsAddHaarMeasure]
    {A : Set (V × ℝ)} (hc : Convex ℝ A) (ho : IsOpen A)
    (hf : μ (Prod.fst '' A) ≠ ⊤) {lower upper : ℝ}
    (hb : ∀ y t, (y,t) ∈ A → t ∈ Icc lower upper)
    {center : V} {lo hi : ℝ} (hr : lo < hi) (a : (center,lo) ∈ A) (b : (center,hi) ∈ A)
    {L : ℝ} (hL : 1 ≤ L) :
    let D := Prod.fst '' A
    let ℓ := fun y : V => volume.real (Prod.mk y ⁻¹' A)
    let F := deficit (μ.restrict D) ℓ
    |(∫ t in Ioi (1/L), F t / t^2) - μ.real D * Real.log L - finitePart F (μ.real D)| ≤
      (((Module.finrank ℝ V : ℝ) + 1) * μ.real D / (hi-lo)) / L := by
  intro D ℓ F
  have : IsFiniteMeasure (μ.restrict D) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hf.lt_top⟩
  have hm : Measurable ℓ :=
    (measurable_measure_prodMk_left (ν := volume) ho.measurableSet).ennreal_toReal
  have bound (y : V) : Prod.mk y ⁻¹' A ⊆ Icc lower upper := fun _ ht => hb _ _ ht
  have fin : volume (Icc lower upper) ≠ ⊤ := by simp [Real.volume_Icc]
  have wide : ∀ y v w, (y,v) ∈ A → (y,w) ∈ A → w - v ≤ ℓ y := by
    intro y v w hv hw
    have hconv : Convex ℝ (Prod.mk y ⁻¹' A) := by
      intro u hu z hz p q hp hq hpq
      have h := hc hu hz hp hq hpq
      change (p • y + q • y, p • u + q • z) ∈ A at h
      rwa [← add_smul, hpq, one_smul] at h
    by_cases h : v ≤ w
    · rw [← Real.volume_real_Ioo_of_le h]
      exact measureReal_mono (fun _ ht => hconv.ordConnected.out hv hw ⟨ht.1.le,ht.2.le⟩)
        (measure_ne_top_of_subset (bound y) fin)
    · exact (sub_nonpos.mpr (le_of_not_ge h)).trans measureReal_nonneg
  let C := ((Module.finrank ℝ V : ℝ) + 1) * μ.real D / (hi-lo)
  have tail (t : ℝ) (ht : 0 < t) : (μ.restrict D).real {i | ℓ i < t} ≤ C * t := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (convex_linear_tail μ hc hr a b hm wide hf ht)
    rw [ENNReal.toReal_ofReal (by have : 0 < hi-lo := sub_pos.mpr hr; positivity)] at h
    exact h.trans_eq (by unfold C D; ring)
  have result := integral_error (μ.restrict D) hm (Filter.Eventually.of_forall
    (fun _ => measureReal_nonneg)) (Filter.Eventually.of_forall
      (fun i => measureReal_mono (bound i) fin)) tail hL
  simpa only [F,C,measureReal_def, Measure.restrict_apply_univ] using result

end Continuum.ConvexDeficit
