module

public import Continuum.Chords
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Convex.Basic

/-!
# Short chords and logarithmic integrability

A linear bound on the mass of short sections becomes an exponential bound
for the negative logarithm. Homothetic contraction of a convex body with
an interior vertical segment supplies the linear bound.
-/

public section

open MeasureTheory Set

namespace Continuum.ShortChords

/-- A linear small-length bound controls the negative logarithm by
Cavalieri's formula. A global upper bound controls the positive part. -/
theorem integrable_log_of_linear_tail {ι : Type*} [MeasurableSpace ι]
    (μ : Measure ι) [IsFiniteMeasure μ] {length : ι → ℝ}
    (hℓ : Measurable length) (hpos : ∀ᵐ i ∂μ, 0 < length i)
    {K M : ℝ} (hmax : ∀ᵐ i ∂μ, length i ≤ M)
    (htail : ∀ t > 0, μ {i | length i < t} ≤ ENNReal.ofReal (K * t)) :
    Integrable (fun i => Real.log (length i)) μ := by
  let F : ι → ℝ := fun i => max 0 (-Real.log (length i))
  let G : ι → ℝ := fun i => max 0 (Real.log (length i))
  have hm : Measurable (fun i => Real.log (length i)) := Real.measurable_log.comp hℓ
  have hF : Measurable F := measurable_const.max hm.neg
  have hFn : 0 ≤ᵐ[μ] F := ae_of_all μ (fun i => le_max_left ..)
  have hFi : Integrable F μ := by
    refine ⟨hF.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hFn,
      lintegral_eq_lintegral_meas_lt μ hFn hF.aemeasurable]
    calc
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (K * Real.exp (-t)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0 : ℝ))]
          with t ht
        have ht' : 0 < t := ht
        refine le_trans (measure_mono_ae ?_) (htail (Real.exp (-t)) (Real.exp_pos _))
        filter_upwards [hpos] with i hi hti
        have hn : t < -Real.log (length i) := by
          change t < max 0 (-Real.log (length i)) at hti
          exact (lt_max_iff.mp hti).resolve_left (not_lt.mpr ht'.le)
        exact (Real.log_lt_iff_lt_exp hi).mp (by linarith)
      _ < ⊤ := by
        have he : IntegrableOn (fun t : ℝ => K * Real.exp (-t)) (Ioi 0) := by
          change Integrable (fun t : ℝ => K * Real.exp (-t)) (volume.restrict (Ioi 0))
          simpa only [neg_one_mul] using (integrableOn_exp_mul_Ioi
            (a := -1) (by norm_num) (0 : ℝ)).const_mul K
        exact he.lintegral_lt_top
  have hGi : Integrable G μ := by
    refine (integrable_const (max 0 (Real.log (max 1 M)))).mono'
      (measurable_const.max hm).aestronglyMeasurable ?_
    filter_upwards [hpos, hmax] with i hp hb
    change ‖max 0 (Real.log (length i))‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left ..)]
    exact max_le_max le_rfl (Real.log_le_log hp (hb.trans (le_max_right 1 M)))
  apply (hGi.sub hFi).congr
  exact ae_of_all μ (fun i => by
    change max 0 (Real.log (length i)) - max 0 (-Real.log (length i)) = _
    by_cases h : 0 ≤ Real.log (length i)
    · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_zero]
    · have hn := le_of_not_ge h
      rw [max_eq_left hn, max_eq_right (neg_nonneg.mpr hn), zero_sub, neg_neg])

private theorem one_sub_pow_le {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (n : ℕ) :
    1 - (1 - s)^n ≤ (n : ℝ) * s := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [pow_succ, Nat.cast_succ]
    have h₁ : (1 - s)^n ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hs') (sub_le_self _ hs)
    nlinarith only [h, mul_le_mul_of_nonneg_right h₁ hs]

section Geometry

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A convex set containing a vertical segment of length r transfers
a segment of length s*r to every point in the (1-s) contraction of
its projection about the original segment. -/
theorem homothety_length_lower {A : Set (V × ℝ)} (hc : Convex ℝ A)
    {center : V} {lo hi : ℝ} (ha : (center, lo) ∈ A) (hb : (center, hi) ∈ A)
    {length : V → ℝ} (hwidth : ∀ y a b, (y,a) ∈ A → (y,b) ∈ A → b - a ≤ length y)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    AffineMap.homothety center (1 - s) '' (Prod.fst '' A) ⊆
      {y | s * (hi - lo) ≤ length y} := by
  rintro y ⟨z, ⟨⟨x,v⟩, hx, rfl⟩, rfl⟩
  have h₁ := hc ha hx hs (sub_nonneg.mpr hs') (by ring : s + (1 - s) = 1)
  have h₂ := hc hb hx hs (sub_nonneg.mpr hs') (by ring : s + (1 - s) = 1)
  have haff : AffineMap.homothety center (1 - s) x = s • center + (1 - s) • x := by
    rw [AffineMap.homothety_apply]
    simp only [vsub_eq_sub, vadd_eq_add, smul_sub, sub_smul, one_smul]
    abel
  change s * (hi-lo) ≤ length (AffineMap.homothety center (1 - s) x)
  rw [haff]
  change (s • center + (1 - s) • x, s * lo + (1 - s) * v) ∈ A at h₁
  change (s • center + (1 - s) • x, s * hi + (1 - s) * v) ∈ A at h₂
  have e := hwidth _ _ _ h₁ h₂
  nlinarith only [e]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The projected measure of chords shorter than t is at most a
constant times t. The finite volume and the central chord fix the
constant. Dimension zero is covered by using dim+1. -/
theorem convex_linear_tail (μ : Measure V) [μ.IsAddHaarMeasure]
    {A : Set (V × ℝ)} (hc : Convex ℝ A) {center : V} {lo hi : ℝ}
    (hr : lo < hi) (ha : (center,lo) ∈ A) (hb : (center,hi) ∈ A)
    {length : V → ℝ} (hℓ : Measurable length)
    (hwidth : ∀ y a b, (y,a) ∈ A → (y,b) ∈ A → b - a ≤ length y)
    (hfinite : μ (Prod.fst '' A) ≠ ⊤) {t : ℝ} (ht : 0 < t) :
    (μ.restrict (Prod.fst '' A)) {y | length y < t} ≤
      ENNReal.ofReal (((Module.finrank ℝ V : ℝ) + 1) * μ.real (Prod.fst '' A) *
        (t / (hi - lo))) := by
  let D := Prod.fst '' A
  let n := Module.finrank ℝ V
  have hpos : 0 < hi - lo := sub_pos.mpr hr
  rw [Measure.restrict_apply (measurableSet_lt hℓ measurable_const)]
  have hbelow : μ ({y | length y < t} ∩ D) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right hfinite
  rw [← ENNReal.ofReal_toReal hbelow]
  apply ENNReal.ofReal_le_ofReal
  change μ.real ({y | length y < t} ∩ D) ≤ ((n : ℝ) + 1) * μ.real D * (t / (hi - lo))
  by_cases htr : t ≤ hi - lo
  · let s := t / (hi - lo)
    have hs : 0 ≤ s := div_nonneg ht.le hpos.le
    have hs' : s ≤ 1 := (div_le_one hpos).mpr htr
    let H := AffineMap.homothety center (1 - s) '' D
    have hsH : H ⊆ D \ {y | length y < t} := by
      intro y hy
      have hy₀ := homothety_length_lower hc ha hb hwidth hs hs' hy
      change s * (hi - lo) ≤ length y at hy₀
      have hy₁ : t ≤ length y := by
        simpa only [s, div_mul_cancel₀ _ hpos.ne'] using hy₀
      refine ⟨?_, not_lt.mpr hy₁⟩
      rcases hy with ⟨z, ⟨⟨x,v⟩, hx, rfl⟩, rfl⟩
      have h : AffineMap.homothety center (1 - s) x = s • center + (1 - s) • x := by
        rw [AffineMap.homothety_apply]
        simp only [vsub_eq_sub, vadd_eq_add, smul_sub, sub_smul, one_smul]
        abel
      rw [h]
      exact ⟨_, hc ha hx hs (sub_nonneg.mpr hs') (by ring), rfl⟩
    have hsize : μ.real H = (1 - s)^n * μ.real D := by
      simp only [H, Measure.real, Measure.addHaar_image_homothety, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (abs_nonneg _)]
      rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hs') _)]
    have hleft := measureReal_mono hsH (measure_ne_top_of_subset sdiff_subset hfinite)
    have hpart := measureReal_inter_add_sdiff (μ := μ) (s := D)
      (show MeasurableSet {y | length y < t} from measurableSet_lt hℓ measurable_const) hfinite
    rw [inter_comm] at hpart
    have hnum := mul_le_mul_of_nonneg_right (one_sub_pow_le hs hs' n)
      (measureReal_nonneg (μ := μ) (s := D))
    rw [hsize] at hleft
    change μ.real ({y | length y < t} ∩ D) ≤ ((n : ℝ) + 1) * μ.real D * s
    nlinarith only [hnum, hleft, hpart, mul_nonneg hs (measureReal_nonneg (μ := μ) (s := D))]
  · have hs : 1 ≤ t / (hi - lo) := (le_div_iff₀ hpos).mpr (by linarith)
    have hn : 1 ≤ (n : ℝ) + 1 := by
      have hnn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
      linarith
    have hupper : μ.real D ≤ ((n : ℝ) + 1) * μ.real D * (t / (hi - lo)) := by
      calc
        _ = 1 * μ.real D := by rw [one_mul]
        _ ≤ (((n : ℝ) + 1) * (t / (hi - lo))) * μ.real D :=
          mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hn hs) measureReal_nonneg
        _ = _ := by ring
    exact (measureReal_mono inter_subset_right hfinite).trans hupper

/-- Open convex bodies have an integrable logarithm of the chord length
on their finite-volume projection. A finite upper length bound supplies
the positive-log estimate. -/
theorem integrableOn_log_convex_projection (μ : Measure V) [μ.IsAddHaarMeasure]
    {A : Set (V × ℝ)} (hc : Convex ℝ A) (hopen : IsOpen A)
    (hD : MeasurableSet (Prod.fst '' A)) (hfinite : μ (Prod.fst '' A) ≠ ⊤)
    {center : V} {lo hi : ℝ} (hr : lo < hi) (ha : (center,lo) ∈ A) (hb : (center,hi) ∈ A)
    {length : V → ℝ} (hℓ : Measurable length)
    (hwidth : ∀ y a b, (y,a) ∈ A → (y,b) ∈ A → b - a ≤ length y)
    {M : ℝ} (hmax : ∀ y ∈ Prod.fst '' A, length y ≤ M) :
    IntegrableOn (fun y => Real.log (length y)) (Prod.fst '' A) μ := by
  let D := Prod.fst '' A
  let K := ((Module.finrank ℝ V : ℝ) + 1) * μ.real D / (hi - lo)
  have : IsFiniteMeasure (μ.restrict D) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hfinite.lt_top⟩
  apply integrable_log_of_linear_tail (μ.restrict D) hℓ (K := K) (M := M)
  · filter_upwards [ae_restrict_mem hD] with y hy
    rcases hy with ⟨⟨z,v⟩, hz, rfl⟩
    have ho : IsOpen ((fun w : ℝ => (z,w)) ⁻¹' A) :=
      hopen.preimage (continuous_const.prodMk continuous_id)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho v hz
    have hmem : v + ε / 2 ∈ Metric.ball v ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      have he : v + ε / 2 - v = ε / 2 := by ring
      rw [he, abs_of_pos (half_pos hε)]
      linarith
    exact (show 0 < v + ε / 2 - v by linarith).trans_le (hwidth _ _ _ hz (hball hmem))
  · filter_upwards [ae_restrict_mem hD] with y hy
    exact hmax y hy
  · intro t ht
    have hh := convex_linear_tail μ hc hr ha hb hℓ hwidth hfinite ht
    convert hh using 2
    simp only [K, D]
    ring

/-- The length function can be the actual Lebesgue measure of the
vertical section. Bounded height controls all section lengths. -/
theorem integrableOn_log_section_length (μ : Measure V) [μ.IsAddHaarMeasure]
    {A : Set (V × ℝ)} (hc : Convex ℝ A) (hopen : IsOpen A)
    (hfinite : μ (Prod.fst '' A) ≠ ⊤) {lower upper : ℝ}
    (hbounded : ∀ y t, (y,t) ∈ A → t ∈ Icc lower upper)
    {center : V} {lo hi : ℝ} (hr : lo < hi) (ha : (center,lo) ∈ A) (hb : (center,hi) ∈ A) :
    IntegrableOn (fun y : V => Real.log (volume.real (Prod.mk y ⁻¹' A)))
      (Prod.fst '' A) μ := by
  let length : V → ℝ := fun y => volume.real (Prod.mk y ⁻¹' A)
  have hℓ : Measurable length :=
    (measurable_measure_prodMk_left (ν := volume) hopen.measurableSet).ennreal_toReal
  have hFin : volume (Icc lower upper) ≠ ⊤ := by simp [Real.volume_Icc]
  have hh (y : V) : Prod.mk y ⁻¹' A ⊆ Icc lower upper :=
    fun _ ht => hbounded _ _ ht
  have hM : ∀ y ∈ Prod.fst '' A, length y ≤ volume.real (Icc lower upper) :=
    fun y _ => measureReal_mono (hh y) hFin
  have hwidth : ∀ y a b, (y,a) ∈ A → (y,b) ∈ A → b - a ≤ length y := by
    intro y a b h₁ h₂
    have hconv : Convex ℝ (Prod.mk y ⁻¹' A) := by
      intro u hu v hv p q hp hq hpq
      have h := hc hu hv hp hq hpq
      change (p • y + q • y, p • u + q • v) ∈ A at h
      rwa [← add_smul, hpq, one_smul] at h
    by_cases hab : a ≤ b
    · rw [← Real.volume_real_Ioo_of_le hab]
      exact measureReal_mono (fun _ ht =>
        hconv.ordConnected.out h₁ h₂ ⟨ht.1.le, ht.2.le⟩)
        (measure_ne_top_of_subset (hh y) hFin)
    · exact (sub_nonpos.mpr (le_of_not_ge hab)).trans measureReal_nonneg
  exact integrableOn_log_convex_projection μ hc hopen
    (isOpenMap_fst A hopen).measurableSet hfinite hr ha hb hℓ hwidth hM

end Geometry

#print axioms integrable_log_of_linear_tail
#print axioms homothety_length_lower
#print axioms convex_linear_tail
#print axioms integrableOn_log_convex_projection
#print axioms integrableOn_log_section_length

end Continuum.ShortChords
