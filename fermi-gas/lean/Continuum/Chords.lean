module

public import Continuum.RayDeficit

/-!
# Integrating the finite part over a family of interval chords

A finite transverse measure and integrable logarithm of the chord length
allow small chords as well as long ones. The bound on the absolute integral
is what justifies exchanging the transverse and ray integrals.
-/

public section

open MeasureTheory Set

namespace Continuum.Chords

open Continuum.RayDeficit

private noncomputable def chord (ℓ t : ℝ) : ℝ :=
  (min t ℓ - if t ≤ 1 then t else 0) / t ^ 2

private theorem ae_ne_one : ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)), t ≠ 1 :=
  ae_restrict_of_ae (by simp [ae_iff])

private theorem chord_integral {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∫ t in Ioi 0, chord ℓ t) = 1 + Real.log ℓ := by
  rw [← interval_finitePart hℓ, finitePart_eq_strict_cutoff]
  apply integral_congr_ae
  filter_upwards [ae_ne_one] with t ht
  by_cases h : t < 1
  · simp [chord, h, h.le]
  · have h' := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm ht)
    simp [chord, h, h'.not_ge]

private theorem chord_integrable {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IntegrableOn (chord ℓ) (Ioi 0) := by
  have hm : Measurable (chord ℓ) := by
    exact ((measurable_id.min measurable_const).sub
      (measurable_id.piecewise measurableSet_Iic measurable_const)).div
      (measurable_id.pow_const 2)
  have hsmall : IntegrableOn (chord ℓ) (Ioc 0 1) := by
    refine (integrableOn_const (C := ℓ⁻¹) (by simp [Real.volume_Ioc])).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume) (s := Ioc (0 : ℝ) 1)]
      with t ht
    rw [Real.norm_eq_abs, chord, ite_eq_left ht.2, abs_div, abs_of_nonneg (sq_nonneg t),
      div_le_iff₀ (sq_pos_of_pos ht.1)]
    by_cases h : t ≤ ℓ
    · rw [min_eq_left h, sub_self, abs_zero]
      positivity
    · have e := lt_of_not_ge h
      rw [min_eq_right e.le, abs_of_nonpos (sub_nonpos.mpr e.le),
        mul_comm, ← div_eq_mul_inv, le_div_iff₀ hℓ]
      nlinarith only [mul_le_mul_of_nonneg_left e.le ht.1.le,
        mul_nonneg hℓ.le hℓ.le]
  have hlarge : IntegrableOn (chord ℓ) (Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) zero_lt_one).const_mul ℓ).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (1 : ℝ))]
      with t ht
    have ht' : 1 < t := ht
    have ht₀ := zero_lt_one.trans ht'
    simp only [chord, ite_eq_right ht'.not_ge, sub_zero, Real.norm_eq_abs]
    rw [abs_of_nonneg (div_nonneg (le_min ht₀.le hℓ.le) (sq_nonneg _)),
      Real.rpow_neg ht₀.le, Real.rpow_two, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hsmall.union hlarge

private theorem tail (ℓ : ℝ) (hs : ℓ ≤ 1) :
    (∫ t in Ioi (1 : ℝ), chord ℓ t) = ℓ := by
  calc
    _ = ∫ t in Ioi (1 : ℝ), ℓ * t ^ (-2 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have h : 1 < t := ht
      simp [chord, h.not_ge, min_eq_right (hs.trans h.le), Real.rpow_neg
        (zero_le_one.trans h.le), div_eq_mul_inv]
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num)]
      · norm_num
      · exact zero_lt_one

private theorem abs_integral_eq_twice_tail_sub {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∫ t in Ioi 0, ‖chord ℓ t‖) =
      2 * (∫ t in Ioi 1, chord ℓ t) - (1 + Real.log ℓ) := by
  have hi := chord_integrable hℓ
  have small : (∫ t in (0 : ℝ)..1, ‖chord ℓ t‖) =
      -(∫ t in (0 : ℝ)..1, chord ℓ t) := by
    rw [← intervalIntegral.integral_neg, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change ‖chord ℓ t‖ = -chord ℓ t
    rw [Real.norm_eq_abs, abs_of_nonpos]
    rw [chord, ite_eq_left ht.2]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (min_le_left _ _)) (sq_nonneg _)
  have large : (∫ t in Ioi (1 : ℝ), ‖chord ℓ t‖) = ∫ t in Ioi (1 : ℝ), chord ℓ t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 1 < t := ht
    change ‖chord ℓ t‖ = chord ℓ t
    rw [Real.norm_eq_abs, abs_of_nonneg]
    simp only [chord, ite_eq_right ht'.not_ge, sub_zero]
    exact div_nonneg (le_min (zero_le_one.trans ht'.le) hℓ.le) (sq_nonneg _)
  have hn : IntegrableOn (fun t => ‖chord ℓ t‖) (Ioi 0) := hi.norm
  have habs := intervalIntegral.integral_interval_add_Ioi hn
    (hn.mono_set (Ioi_subset_Ioi zero_le_one))
  have hsgn := intervalIntegral.integral_interval_add_Ioi hi
    (hi.mono_set (Ioi_subset_Ioi zero_le_one))
  have hterm := chord_integral hℓ
  rw [small, large] at habs
  linarith only [hterm, habs, hsgn]

/-- Absolute ray integrability has a single logarithmic cost in the chord
length, even as the length approaches zero. -/
theorem chord_absolute_bound {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∫ t in Ioi 0, ‖(min t ℓ - if t ≤ 1 then t else 0) / t ^ 2‖) ≤
      1 + |Real.log ℓ| := by
  change (∫ t in Ioi 0, ‖chord ℓ t‖) ≤ _
  rw [abs_integral_eq_twice_tail_sub hℓ]
  rcases le_total ℓ 1 with h | h
  · rw [tail ℓ h, abs_of_nonpos (Real.log_nonpos hℓ.le h)]
    linarith
  · have hE : (∫ t in Ioi (1 : ℝ), chord ℓ t) = 1 + Real.log ℓ := by
      have hv := interval_cutoff zero_lt_one h
      rw [div_one] at hv
      rw [← hv]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht' : 1 < t := ht
      simp [chord, ht'.not_ge]
    rw [hE, abs_of_nonneg (Real.log_nonneg h)]
    linarith

/-- The directional volume deficit represented by a measurable family of
interval lengths. -/
@[expose] noncomputable def deficit {ι : Type*} [MeasurableSpace ι]
    (μ : Measure ι) (length : ι → ℝ) (t : ℝ) : ℝ :=
  ∫ i, min t (length i) ∂μ

/-- Under transverse slicing, Fubini identifies the finite part with the
integral of the exact chord answer. No positive lower bound on the lengths
is needed. -/
theorem finitePart_eq_integral {ι : Type*} [MeasurableSpace ι]
    (μ : Measure ι) [IsFiniteMeasure μ] {length : ι → ℝ}
    (hℓ : Measurable length) (hpos : ∀ i, 0 < length i)
    (hlog : Integrable (fun i => Real.log (length i)) μ) :
    finitePart (deficit μ length) (μ.real univ) = ∫ i, 1 + Real.log (length i) ∂μ := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let K : ι × ℝ → ℝ := fun p => chord (length p.1) p.2
  have hK : Measurable K := by
    unfold K chord
    refine ((measurable_snd.min (hℓ.comp measurable_fst)).sub ?_).div
      (measurable_snd.pow_const 2)
    exact measurable_snd.piecewise
      (measurableSet_Iic.preimage measurable_snd) measurable_const
  have hnorm : Integrable (fun i => ∫ t, ‖K (i, t)‖ ∂ν) μ := by
    refine ((integrable_const (1 : ℝ)).add hlog.norm).mono' ?_ ?_
    · exact (hK.norm.stronglyMeasurable.integral_prod_right'
        (ν := ν)).aestronglyMeasurable
    · apply ae_of_all μ
      intro i
      have hn : 0 ≤ ∫ t, ‖K (i, t)‖ ∂ν := integral_nonneg (fun _ => norm_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hn]
      exact chord_absolute_bound (hpos i)
  have hprod : Integrable K (μ.prod ν) :=
    (integrable_prod_iff hK.aestronglyMeasurable).mpr
      ⟨ae_of_all μ (fun i => chord_integrable (hpos i)), hnorm⟩
  have hslice (t : ℝ) (ht : 0 < t) :
      (deficit μ length t - if t ≤ 1 then t * μ.real univ else 0) / t ^ 2 =
      ∫ i, K (i,t) ∂μ := by
    have hmin : Integrable (fun i => min t (length i)) μ := by
      refine (integrable_const t).mono' (measurable_const.min hℓ).aestronglyMeasurable ?_
      apply ae_of_all μ
      intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min ht.le (hpos i).le)]
      exact min_le_left _ _
    unfold K chord deficit
    dsimp only
    by_cases h : t ≤ 1
    · simp only [ite_eq_left h]
      rw [integral_div, integral_sub hmin (integrable_const t), integral_const, smul_eq_mul]
      ring
    · simp only [ite_eq_right h, sub_zero, integral_div]
  calc
    _ = ∫ t, (∫ i, K (i,t) ∂μ) ∂ν := by
      rw [finitePart_eq_strict_cutoff]
      apply integral_congr_ae
      filter_upwards [ae_ne_one, ae_restrict_mem measurableSet_Ioi
        (μ := volume) (s := Ioi (0 : ℝ))] with t ht ht₀
      by_cases h : t < 1
      · simpa only [ite_eq_left h, ite_eq_left h.le] using hslice t ht₀
      · have h' := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm ht)
        simpa only [ite_eq_right h, ite_eq_right h'.not_ge] using hslice t ht₀
    _ = ∫ i, (∫ t, K (i,t) ∂ν) ∂μ := by
      exact (integral_integral_swap hprod).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all μ (fun i => chord_integral (hpos i))

/-- When each section is an interval, the deficit in the chord formula
can be given directly as the integral of the Lebesgue overlap deficits. -/
theorem overlap_finitePart_eq_integral {ι : Type*} [MeasurableSpace ι]
    (μ : Measure ι) [IsFiniteMeasure μ] {a b : ι → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hab : ∀ i, a i < b i)
    (hlog : Integrable (fun i => Real.log (b i - a i)) μ) :
    finitePart (fun t => ∫ i, intervalDeficit (a i) (b i) t ∂μ) (μ.real univ) =
      ∫ i, 1 + Real.log (b i - a i) ∂μ := by
  rw [← finitePart_eq_integral μ (length := fun i => b i - a i)
    (hb.sub ha) (fun i => sub_pos.mpr (hab i)) hlog]
  rw [finitePart_eq_strict_cutoff, finitePart_eq_strict_cutoff]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change ((∫ i, intervalDeficit (a i) (b i) t ∂μ)
      - (if t < 1 then t * μ.real univ else 0)) / t ^ 2 =
    ((∫ i, min t (b i - a i) ∂μ) - (if t < 1 then t * μ.real univ else 0)) / t ^ 2
  simp_rw [intervalDeficit_eq (hab _) (le_of_lt ht)]

/-- With a common finite transverse measure in each direction, joint log
integrability gives the formula after taking the outer directional average. -/
theorem average_finitePart_eq_integral {ι κ : Type*} [MeasurableSpace ι] [MeasurableSpace κ]
    (ρ : Measure ι) [IsFiniteMeasure ρ] (μ : Measure κ) [IsFiniteMeasure μ]
    {length : ι → κ → ℝ} (hℓ : Measurable (Function.uncurry length))
    (hpos : ∀ d x, 0 < length d x)
    (hlog : Integrable (fun p : ι × κ => Real.log (length p.1 p.2)) (ρ.prod μ)) :
    (∫ d, finitePart (deficit μ (length d)) (μ.real univ) ∂ρ) =
      ∫ p : ι × κ, 1 + Real.log (length p.1 p.2) ∂ρ.prod μ := by
  have hswap := integral_integral (f := fun d x => 1 + Real.log (length d x))
    ((integrable_const (1 : ℝ)).add hlog)
  rw [← hswap]
  apply integral_congr_ae
  filter_upwards [hlog.prod_right_ae] with d h
  exact finitePart_eq_integral μ (hℓ.comp measurable_prodMk_left) (hpos d) h

/-- Zero-length sections can be included in the ambient transverse
space. Only the positive-length sections contribute to the coefficient
of the logarithm or to the residual. -/
theorem finitePart_nonnegative_length {ι : Type*} [MeasurableSpace ι]
    (μ : Measure ι) [IsFiniteMeasure μ] {length : ι → ℝ} (hℓ : Measurable length)
    (hnonneg : ∀ i, 0 ≤ length i)
    (hlog : IntegrableOn (fun i => Real.log (length i)) {i | 0 < length i} μ) :
    finitePart (deficit μ length) (μ.real {i | 0 < length i}) =
      ∫ i in {i | 0 < length i}, 1 + Real.log (length i) ∂μ := by
  let S : Set ι := {i | 0 < length i}
  let positiveLength : ι → ℝ := S.piecewise length (fun _ => 1)
  have hs : MeasurableSet S := measurableSet_Ioi.preimage hℓ
  have hmeas : Measurable positiveLength := hℓ.piecewise hs measurable_const
  have hagree {i : ι} (hi : i ∈ S) : positiveLength i = length i := by
    simp [positiveLength, hi]
  have hpos (i : ι) : 0 < positiveLength i := by
    by_cases hi : i ∈ S
    · rw [hagree hi]
      exact hi
    · simp [positiveLength, hi]
  have hlp : IntegrableOn (fun i => Real.log (positiveLength i)) S μ :=
    hlog.congr_fun (fun _ hi => (congrArg Real.log (hagree hi)).symm) hs
  have hdef {t : ℝ} (ht : 0 < t) :
      deficit (μ.restrict S) positiveLength t = deficit μ length t := by
    rw [deficit, deficit, ← integral_indicator hs]
    apply integral_congr_ae
    apply ae_of_all μ
    intro i
    by_cases hi : i ∈ S
    · rw [indicator_of_mem hi, hagree hi]
    · have hzero : length i = 0 := le_antisymm (le_of_not_gt hi) (hnonneg i)
      simp [hi, hzero, min_eq_right ht.le]
  have hresult := finitePart_eq_integral (μ.restrict S) hmeas hpos hlp
  rw [Measure.real, Measure.restrict_apply_univ] at hresult
  calc
    _ = finitePart (deficit (μ.restrict S) positiveLength) (μ.real S) := by
      rw [finitePart_eq_strict_cutoff, finitePart_eq_strict_cutoff]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [hdef ht]
    _ = ∫ i in S, 1 + Real.log (positiveLength i) ∂μ := hresult
    _ = _ := by
      apply setIntegral_congr_fun hs
      intro i hi
      dsimp only
      rw [hagree hi]

/-- The occupied transverse domain may vary with direction inside a common
parameter space. The right-hand integral is over the measurable set of
positive-length sections. -/
theorem average_finitePart_nonnegative_length {ι κ : Type*}
    [MeasurableSpace ι] [MeasurableSpace κ]
    (ρ : Measure ι) [IsFiniteMeasure ρ] (μ : Measure κ) [IsFiniteMeasure μ]
    {length : ι → κ → ℝ} (hℓ : Measurable (Function.uncurry length))
    (hnonneg : ∀ d x, 0 ≤ length d x)
    (hlog : Integrable (fun p : ι × κ => Real.log (length p.1 p.2)) (ρ.prod μ)) :
    (∫ d, finitePart (deficit μ (length d)) (μ.real {x | 0 < length d x}) ∂ρ) =
      ∫ p : ι × κ in {p | 0 < length p.1 p.2},
        1 + Real.log (length p.1 p.2) ∂ρ.prod μ := by
  let S : Set (ι × κ) := {p | 0 < length p.1 p.2}
  have hs : MeasurableSet S := measurableSet_Ioi.preimage hℓ
  let F : ι × κ → ℝ := S.indicator (fun p => 1 + Real.log (length p.1 p.2))
  have hF : Integrable F (ρ.prod μ) := ((integrable_const (1 : ℝ)).add hlog).indicator hs
  rw [← integral_indicator hs]
  have hswap := integral_integral (f := fun i x => F (i,x)) hF
  rw [← hswap]
  apply integral_congr_ae
  filter_upwards [hlog.prod_right_ae] with d hd
  have hdm : Measurable (length d) := hℓ.comp measurable_prodMk_left
  have hSd : MeasurableSet {x | 0 < length d x} := measurableSet_Ioi.preimage hdm
  have h := finitePart_nonnegative_length μ hdm (hnonneg d) hd.integrableOn
  change finitePart (deficit μ (length d)) (μ.real {x | 0 < length d x}) =
    ∫ x, F (d,x) ∂μ
  rw [h, ← integral_indicator hSd]
  rfl

#print axioms chord_absolute_bound
#print axioms finitePart_eq_integral
#print axioms overlap_finitePart_eq_integral
#print axioms average_finitePart_eq_integral
#print axioms finitePart_nonnegative_length
#print axioms average_finitePart_nonnegative_length

end Continuum.Chords
