module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The geometric finite part for a directional deficit

A measurable deficit with a bounded quadratic error at the origin has a
renormalized inverse-square integral. The cutoff expansion below gives a
pointwise error bound uniform in any parameters entering only through the
stated constants. For an interval chord the residual is \(1+\log \ell\).
-/

public section

open MeasureTheory Set

namespace Continuum.RayDeficit

/-- The unit-cutoff subtraction leaves the same integral if its endpoint is
included. The closed cutoff makes the integrand on \((0,1]\) exact. -/
noncomputable def centered (deficit : ℝ → ℝ) (slope : ℝ) (t : ℝ) : ℝ :=
  (deficit t - if t ≤ 1 then t * slope else 0) / t ^ 2

/-- The directional finite part in the geometric contribution to the area term. -/
noncomputable def finitePart (deficit : ℝ → ℝ) (slope : ℝ) : ℝ :=
  ∫ t in Ioi 0, centered deficit slope t

private theorem integrable_inverse_square {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Ioi c) := by
  refine (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hc).congr_fun
    (fun x hx => ?_) measurableSet_Ioi
  change x ^ (-2 : ℝ) = (x ^ 2)⁻¹
  rw [Real.rpow_neg (hc.trans hx).le, Real.rpow_two]

private theorem integral_inverse_square {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi c, (t ^ 2)⁻¹ = c⁻¹ := by
  have h : (∫ t : ℝ in Ioi c, t ^ (-2 : ℝ)) = c⁻¹ := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hc]
    norm_num [Real.rpow_neg_one]
  rw [← h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change (x ^ 2)⁻¹ = x ^ (-2 : ℝ)
  rw [Real.rpow_neg (hc.trans hx).le, Real.rpow_two]

private theorem integrable_cutoff {deficit : ℝ → ℝ} (hm : Measurable deficit)
    {B c : ℝ} (hB : ∀ t > 0, |deficit t| ≤ B) (hc : 0 < c) :
    IntegrableOn (fun t => deficit t / t ^ 2) (Ioi c) := by
  refine ((integrable_inverse_square hc).const_mul B).mono'
    (hm.div (measurable_id.pow_const 2)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi c)] with t ht
  have ht' : 0 < t := hc.trans ht
  simpa [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg t), div_eq_mul_inv] using
    mul_le_mul_of_nonneg_right (hB t ht') (inv_nonneg.mpr (sq_nonneg t))

private theorem centered_bound {deficit : ℝ → ℝ} {slope C t : ℝ}
    (hC : ∀ t ∈ Ioc (0 : ℝ) 1, |deficit t - t * slope| ≤ C * t ^ 2)
    (ht : t ∈ Ioc (0 : ℝ) 1) : ‖centered deficit slope t‖ ≤ C := by
  simp only [centered, ite_eq_left ht.2, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (sq_nonneg t)]
  exact (div_le_iff₀ (sq_pos_of_pos ht.1)).mpr (hC t ht)

private theorem centered_measurable {deficit : ℝ → ℝ} (hm : Measurable deficit)
    (slope : ℝ) : Measurable (centered deficit slope) := by
  unfold centered
  refine (hm.sub ?_).div (measurable_id.pow_const 2)
  exact (measurable_id.mul_const slope).piecewise measurableSet_Iic measurable_const

/-- Absolute convergence follows from the quadratic deficit estimate at
the origin and a global volume bound. -/
theorem integrable_centered {deficit : ℝ → ℝ} (hm : Measurable deficit)
    {slope B C : ℝ} (hB : ∀ t > 0, |deficit t| ≤ B)
    (hC : ∀ t ∈ Ioc (0 : ℝ) 1, |deficit t - t * slope| ≤ C * t ^ 2) :
    IntegrableOn (centered deficit slope) (Ioi 0) := by
  have hsmall : IntegrableOn (centered deficit slope) (Ioc 0 1) := by
    refine (integrableOn_const (C := C) (by simp [Real.volume_Ioc])).mono'
      (centered_measurable hm slope).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume) (s := Ioc (0:ℝ) 1)]
      with t ht
    exact centered_bound hC ht
  have hlarge : IntegrableOn (centered deficit slope) (Ioi 1) :=
    (integrable_cutoff hm hB zero_lt_one).congr_fun (fun t ht => by
    have hv : 1 < t := ht
    simp [centered, hv.not_ge]) measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hsmall.union hlarge

private theorem interval_slope {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in a..b, v * t⁻¹ = v * Real.log (b / a) := by
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha hb]

private theorem cutoff_difference {deficit : ℝ → ℝ} (hm : Measurable deficit)
    {slope B C c : ℝ} (hB : ∀ t > 0, |deficit t| ≤ B)
    (hC : ∀ t ∈ Ioc (0 : ℝ) 1, |deficit t - t * slope| ≤ C * t ^ 2)
    (hc : 0 < c) (hc₁ : c ≤ 1) :
    (∫ t in Ioi c, deficit t / t ^ 2) - slope * Real.log (1 / c)
      - finitePart deficit slope = -(∫ t in (0 : ℝ)..c, centered deficit slope t) := by
  have hi := integrable_centered hm hB hC
  have hraw := integrable_cutoff hm hB hc
  have hsmall := intervalIntegral.integral_interval_add_Ioi hi
    (hi.mono_set (Ioi_subset_Ioi hc.le))
  have htail : (∫ t in Ioi (1 : ℝ), centered deficit slope t) =
      ∫ t in Ioi (1 : ℝ), deficit t / t ^ 2 := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have hv : 1 < t := ht
    simp [centered, hv.not_ge]
  have hdiff : (∫ t in c..1, deficit t / t ^ 2) =
      (∫ t in c..1, centered deficit slope t) + slope * Real.log (1 / c) := by
    have hint : IntervalIntegrable (centered deficit slope) volume c 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hc₁).mpr (hi.mono_set fun t ht =>
        hc.trans ht.1)
    have hinv : IntervalIntegrable (fun t : ℝ => slope * t⁻¹) volume c 1 :=
      (ContinuousOn.intervalIntegrable (continuousOn_id.inv₀ (by
        rw [uIcc_of_le hc₁]
        exact fun t ht => (hc.trans_le ht.1).ne'))).const_mul _
    rw [← interval_slope hc zero_lt_one, ← intervalIntegral.integral_add hint hinv]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hc₁]
    intro t ht
    simp only [centered, ite_eq_left ht.2]
    field_simp [(hc.trans_le ht.1).ne']
    ring
  have hr := intervalIntegral.integral_interval_add_Ioi hraw
    (hraw.mono_set (Ioi_subset_Ioi hc₁))
  have hh := intervalIntegral.integral_interval_add_Ioi (hi.mono_set (Ioi_subset_Ioi hc.le))
    (hi.mono_set (Ioi_subset_Ioi zero_le_one))
  rw [hdiff, ← htail] at hr
  unfold finitePart
  linarith only [hsmall, hr, hh]

/-- The truncated geometric integral has its leading logarithm, the full
finite part, and an error of at most the quadratic constant times the cutoff. -/
theorem cutoff_error {deficit : ℝ → ℝ} (hm : Measurable deficit)
    {slope B C c : ℝ} (hB : ∀ t > 0, |deficit t| ≤ B)
    (hC : ∀ t ∈ Ioc (0 : ℝ) 1, |deficit t - t * slope| ≤ C * t ^ 2)
    (hc : 0 < c) (hc₁ : c ≤ 1) :
    |(∫ t in Ioi c, deficit t / t ^ 2) - slope * Real.log (1 / c)
      - finitePart deficit slope| ≤ C * c := by
  rw [cutoff_difference hm hB hC hc hc₁, abs_neg, ← Real.norm_eq_abs]
  simpa [abs_of_nonneg hc.le] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := c)
      (fun _ ht => centered_bound hC ⟨(uIoc_of_le hc.le ▸ ht).1,
        (uIoc_of_le hc.le ▸ ht).2.trans hc₁⟩))

/-- At scale `L`, this is the geometric remainder after removing the
directional leading logarithm. -/
theorem scaled_cutoff_error {deficit : ℝ → ℝ} (hm : Measurable deficit)
    {slope B C L : ℝ} (hB : ∀ t > 0, |deficit t| ≤ B)
    (hC : ∀ t ∈ Ioc (0 : ℝ) 1, |deficit t - t * slope| ≤ C * t ^ 2)
    (hL : 1 ≤ L) :
    |(∫ t in Ioi (1 / L), deficit t / t ^ 2) - slope * Real.log L
      - finitePart deficit slope| ≤ C / L := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hc : 1 / L ≤ 1 := (div_le_iff₀ hLp).mpr (by simpa using hL)
  simpa [one_div, div_eq_mul_inv] using cutoff_error hm hB hC (one_div_pos.mpr hLp) hc

private theorem abs_min_le {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ t > 0, |min t ℓ| ≤ ℓ := by
  intro t ht
  rw [abs_of_nonneg (le_min ht.le hℓ.le)]
  exact min_le_right t ℓ

/-- Exact integral on a chord when the cutoff lies at or below its length. -/
theorem interval_cutoff {ℓ c : ℝ} (hc : 0 < c) (hcℓ : c ≤ ℓ) :
    (∫ t in Ioi c, min t ℓ / t ^ 2) = 1 + Real.log (ℓ / c) := by
  have hℓ := hc.trans_le hcℓ
  have hm : Measurable (fun t : ℝ => min t ℓ) := measurable_id.min measurable_const
  have hi := integrable_cutoff hm (abs_min_le hℓ) hc
  have he := intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi hcℓ))
  have htop : (∫ t in Ioi ℓ, min t ℓ / t ^ 2) = 1 := by
    calc
      _ = ∫ t in Ioi ℓ, ℓ * (t ^ 2)⁻¹ := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        exact congrArg (fun u : ℝ => u / t^2) (min_eq_right ht.le)
      _ = 1 := by rw [integral_const_mul, integral_inverse_square hℓ, mul_inv_cancel₀ hℓ.ne']
  have hmain : (∫ t in c..ℓ, min t ℓ / t ^ 2) = Real.log (ℓ / c) := by
    rw [← integral_inv_of_pos hc hℓ]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hcℓ]
    intro t ht
    change min t ℓ / t ^ 2 = t⁻¹
    rw [min_eq_left ht.2]
    field_simp [(hc.trans_le ht.1).ne']
  rw [htop, hmain, add_comm] at he
  exact he.symm

/-- The exact normalization of each convex chord, including chords shorter
than the subtraction scale. -/
theorem interval_finitePart {ℓ : ℝ} (hℓ : 0 < ℓ) :
    finitePart (fun t => min t ℓ) 1 = 1 + Real.log ℓ := by
  let c := min ℓ 1
  have hc : 0 < c := lt_min hℓ zero_lt_one
  have hcℓ : c ≤ ℓ := min_le_left ℓ 1
  have hc₁ : c ≤ 1 := min_le_right ℓ 1
  have hm : Measurable (fun t : ℝ => min t ℓ) := measurable_id.min measurable_const
  have hC : ∀ t ∈ Ioc (0 : ℝ) 1, |min t ℓ - t * 1| ≤ ℓ⁻¹ * t ^ 2 := by
    intro t ht
    rw [mul_one]
    by_cases h : t ≤ ℓ
    · rw [min_eq_left h, sub_self, abs_zero]
      positivity
    · have hlt := lt_of_not_ge h
      rw [min_eq_right hlt.le, abs_of_nonpos (sub_nonpos.mpr hlt.le)]
      calc
        -(ℓ - t) ≤ t := by linarith
        _ ≤ ℓ⁻¹ * t ^ 2 := by
          rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ hℓ]
          simpa only [pow_two] using mul_le_mul_of_nonneg_left hlt.le ht.1.le
  have hz : (∫ t in (0 : ℝ)..c, centered (fun t => min t ℓ) 1 t) = 0 := by
    calc
      _ = ∫ _ : ℝ in (0 : ℝ)..c, (0 : ℝ) := ?_
      _ = 0 := intervalIntegral.integral_zero
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hc.le]
    intro t ht
    simp [centered, min_eq_left (ht.2.trans hcℓ), ht.2.trans hc₁]
  have h := cutoff_difference hm (abs_min_le hℓ) hC hc hc₁
  rw [interval_cutoff hc hcℓ, one_mul, hz, neg_zero] at h
  rw [Real.log_div hℓ.ne' hc.ne', Real.log_div one_ne_zero hc.ne', Real.log_one] at h
  linarith

/-- The amount of an interval lost when the second copy is shifted by
`-t`, using real-valued Lebesgue measure. -/
noncomputable def intervalDeficit (a b t : ℝ) : ℝ :=
  volume.real (Ioo a b) - volume.real (Ioo a b ∩ (fun x => x + t) ⁻¹' Ioo a b)

theorem intervalDeficit_eq {a b t : ℝ} (hab : a < b) (ht : 0 ≤ t) :
    intervalDeficit a b t = min t (b - a) := by
  have he : Ioo a b ∩ (fun x : ℝ => x + t) ⁻¹' Ioo a b = Ioo a (b - t) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ioo]
    constructor
    · rintro ⟨⟨h₁, _⟩, ⟨_, h₂⟩⟩
      exact ⟨h₁, by linarith⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨h₁, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [intervalDeficit, he, Real.volume_real_Ioo_of_le hab.le, Real.volume_real_Ioo]
  rcases le_total t (b - a) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_right (by linarith), sub_zero]

/-- The computed finite part is the one for the literal overlap of
intervals, with slope one. -/
theorem overlap_finitePart {a b : ℝ} (hab : a < b) :
    finitePart (intervalDeficit a b) 1 = 1 + Real.log (b - a) := by
  rw [← interval_finitePart (sub_pos.mpr hab)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  suffices hh : intervalDeficit a b t = min t (b - a) by
    simp only [centered, hh]
  exact intervalDeficit_eq hab (le_of_lt ht)

/-- Changing the subtraction at the single point `t=1` leaves the
finite part invariant. This gives the strict cutoff in the paper. -/
theorem finitePart_eq_strict_cutoff (deficit : ℝ → ℝ) (slope : ℝ) :
    finitePart deficit slope =
      ∫ t in Ioi (0 : ℝ), (deficit t - if t < 1 then t * slope else 0) / t ^ 2 := by
  apply integral_congr_ae
  have hh : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by simp [ae_iff]
  filter_upwards [ae_restrict_of_ae hh] with t ht
  by_cases h : t < 1
  · simp [centered, h, h.le]
  · have h' := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm ht)
    simp [centered, h, h'.not_ge]

private theorem cutoff_norm_le {deficit : ℝ → ℝ} {c B : ℝ} (hc : 0 < c)
    (hB : ∀ t > 0, |deficit t| ≤ B) :
    ‖∫ t in Ioi c, deficit t / t ^ 2‖ ≤ B * c⁻¹ := by
  calc
    _ ≤ ∫ t in Ioi c, B * (t ^ 2)⁻¹ := by
      apply MeasureTheory.norm_integral_le_of_norm_le
        ((integrable_inverse_square hc).const_mul B)
      filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi c)] with t ht
      simpa [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg t), div_eq_mul_inv] using
        mul_le_mul_of_nonneg_right (hB t (hc.trans ht)) (inv_nonneg.mpr (sq_nonneg t))
    _ = _ := by rw [integral_const_mul, integral_inverse_square hc]

private theorem finitePart_norm_le {deficit : ℝ → ℝ} (hm : Measurable deficit)
    {slope B C : ℝ} (hB : ∀ t > 0, |deficit t| ≤ B)
    (hC : ∀ t ∈ Ioc (0 : ℝ) 1, |deficit t - t * slope| ≤ C * t ^ 2) :
    ‖finitePart deficit slope‖ ≤ C + B := by
  have hi := integrable_centered hm hB hC
  rw [finitePart, ← intervalIntegral.integral_interval_add_Ioi hi
    (hi.mono_set (Ioi_subset_Ioi zero_le_one))]
  have hsmall : ‖∫ t in (0 : ℝ)..1, centered deficit slope t‖ ≤ C := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (f := centered deficit slope) (fun _ ht =>
        centered_bound hC ((uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)) ▸ ht))
  have hlarge : ‖∫ t in Ioi (1 : ℝ), centered deficit slope t‖ ≤ B := by
    have h : (∫ t in Ioi (1 : ℝ), centered deficit slope t) =
        ∫ t in Ioi (1 : ℝ), deficit t / t ^ 2 := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have hv : 1 < t := ht
      simp [centered, hv.not_ge]
    rw [h]
    simpa using cutoff_norm_le zero_lt_one hB
  exact (norm_add_le ..).trans (add_le_add hsmall hlarge)

/-- A finite measure on the directions preserves the explicit cutoff
error. Joint measurability and uniform quadratic and volume bounds suffice
for the outer integrals to exist. -/
theorem averaged_cutoff_error {ι : Type*} [MeasurableSpace ι]
    (μ : Measure ι) [IsFiniteMeasure μ] {deficit : ι → ℝ → ℝ} {slope : ι → ℝ}
    (hm : Measurable (Function.uncurry deficit)) (hs : Measurable slope)
    {B C L : ℝ} (hB : ∀ i t, 0 < t → |deficit i t| ≤ B)
    (hC : ∀ i t, t ∈ Ioc (0 : ℝ) 1 → |deficit i t - t * slope i| ≤ C * t ^ 2)
    (hL : 1 ≤ L) :
    |(∫ i, (∫ t in Ioi (1 / L), deficit i t / t ^ 2) ∂μ)
      - (∫ i, slope i ∂μ) * Real.log L
      - (∫ i, finitePart (deficit i) (slope i) ∂μ)| ≤ (C / L) * μ.real univ := by
  let Q : ι → ℝ := fun i => ∫ t in Ioi (1 / L), deficit i t / t ^ 2
  let F : ι → ℝ := fun i => finitePart (deficit i) (slope i)
  have hc : 0 < 1 / L := one_div_pos.mpr (zero_lt_one.trans_le hL)
  have hmi (i : ι) : Measurable (deficit i) := hm.comp measurable_prodMk_left
  have hQ : Integrable Q μ := by
    refine (integrable_const (B * (1 / L)⁻¹)).mono' ?_ ?_
    · exact ((hm.div (measurable_snd.pow_const 2)).stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Ioi (1 / L)))).aestronglyMeasurable
    · exact ae_of_all μ (fun i => cutoff_norm_le hc (hB i))
  have hF : Integrable F μ := by
    refine (integrable_const (C + B)).mono' ?_ ?_
    · have joint : Measurable (fun p : ι × ℝ => centered (deficit p.1) (slope p.1) p.2) := by
        unfold centered
        refine (hm.sub ?_).div (measurable_snd.pow_const 2)
        exact (measurable_snd.mul (hs.comp measurable_fst)).piecewise
          (measurableSet_Iic.preimage measurable_snd) measurable_const
      exact joint.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · exact ae_of_all μ (fun i => finitePart_norm_le (hmi i) (hB i) (hC i))
  have hSI : Integrable slope μ := by
    refine (integrable_const (B + C)).mono' hs.aestronglyMeasurable (ae_of_all μ ?_)
    intro i
    have h₁ := abs_le.mp (hB i 1 zero_lt_one)
    have h₂ := abs_le.mp (hC i 1 ⟨zero_lt_one, le_rfl⟩)
    simp only [one_mul, one_pow, mul_one] at h₂
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩
  change |(∫ i, Q i ∂μ) - (∫ i, slope i ∂μ) * Real.log L - (∫ i, F i ∂μ)|
    ≤ (C / L) * μ.real univ
  have hfirst : (∫ i, Q i ∂μ) - (∫ i, slope i ∂μ) * Real.log L =
      ∫ i, Q i - slope i * Real.log L ∂μ := by
    rw [← integral_mul_const]
    exact (integral_sub hQ (hSI.mul_const _)).symm
  have hsecond : (∫ i, Q i - slope i * Real.log L ∂μ) - (∫ i, F i ∂μ) =
      ∫ i, Q i - slope i * Real.log L - F i ∂μ :=
    (integral_sub (hQ.sub (hSI.mul_const _)) hF).symm
  rw [hfirst, hsecond, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (ae_of_all μ (fun i =>
    scaled_cutoff_error (hmi i) (hB i) (hC i) hL))

/-- Rescaling the displacement in the inverse-square ray integral changes
the cutoff from one to `1/L`. The factor `amplitude` is the scaling of
the deficit itself. -/
theorem dilation_cutoff (deficit : ℝ → ℝ) {L : ℝ} (hL : 0 < L) (amplitude : ℝ) :
    (∫ t in Ioi (1 : ℝ), amplitude * deficit (t / L) / t ^ 2) =
      (amplitude / L) * ∫ t in Ioi (1 / L), deficit t / t ^ 2 := by
  have h := integral_comp_mul_left_Ioi'
    (fun t => amplitude * deficit (t / L) / t ^ 2) (1 / L) hL
  rw [mul_one_div_cancel hL.ne', smul_eq_mul] at h
  rw [← h]
  have he : (∫ t in Ioi (1 / L), amplitude * deficit (L * t / L) / (L * t) ^ 2) =
      (amplitude / L ^ 2) * ∫ t in Ioi (1 / L), deficit t / t ^ 2 := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    change amplitude * deficit (L * t / L) / (L * t) ^ 2 =
      (amplitude / L ^ 2) * (deficit t / t ^ 2)
    rw [mul_comm L t, mul_div_cancel_right₀ _ hL.ne', mul_pow]
    ring
  rw [he]
  field_simp

/-- The area normalization of a directionally averaged scaled ray
functional. The factor `L^d` reflects the volume scaling of the deficit. -/
theorem normalized_geometric_error {ι : Type*} [MeasurableSpace ι]
    (μ : Measure ι) [IsFiniteMeasure μ] {deficit : ι → ℝ → ℝ} {slope : ι → ℝ}
    (hm : Measurable (Function.uncurry deficit)) (hs : Measurable slope)
    {B C L : ℝ} (hB : ∀ i t, 0 < t → |deficit i t| ≤ B)
    (hC : ∀ i t, t ∈ Ioc (0 : ℝ) 1 → |deficit i t - t * slope i| ≤ C * t ^ 2)
    (hL : 1 ≤ L) (d : ℝ) :
    |L ^ (1 - d) * (∫ i, (∫ t in Ioi (1 : ℝ), L ^ d * deficit i (t / L) / t ^ 2) ∂μ)
      - (∫ i, slope i ∂μ) * Real.log L
      - (∫ i, finitePart (deficit i) (slope i) ∂μ)| ≤ (C / L) * μ.real univ := by
  have hLp := zero_lt_one.trans_le hL
  have hscale : L ^ (1 - d) * (L ^ d / L) = 1 := by
    rw [← mul_div_assoc, ← Real.rpow_add hLp, sub_add_cancel, Real.rpow_one,
      div_self hLp.ne']
  have h : L ^ (1 - d) *
      (∫ i, (∫ t in Ioi (1 : ℝ), L ^ d * deficit i (t / L) / t ^ 2) ∂μ) =
      ∫ i, (∫ t in Ioi (1 / L), deficit i t / t ^ 2) ∂μ := by
    simp_rw [dilation_cutoff _ hLp]
    rw [integral_const_mul, ← mul_assoc, hscale, one_mul]
  rw [h]
  exact averaged_cutoff_error μ hm hs hB hC hL

#print axioms integrable_centered
#print axioms cutoff_error
#print axioms scaled_cutoff_error
#print axioms interval_finitePart
#print axioms overlap_finitePart
#print axioms finitePart_eq_strict_cutoff
#print axioms averaged_cutoff_error
#print axioms dilation_cutoff
#print axioms normalized_geometric_error

end Continuum.RayDeficit
