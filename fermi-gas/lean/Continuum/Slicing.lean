module

public import Continuum.ConvexDeficit

/-!
# The translation deficit of an open convex body

For a vertical translation the loss on each chord is its length capped at
the translation distance. This identifies the geometric integral with the
one-dimensional section calculation and gives a quantitative remainder.
-/

public section
open MeasureTheory Set
open Continuum.Chords Continuum.ConvexDeficit Continuum.ShortChords

namespace Continuum.Slicing

private theorem squeeze_length {S : Set ℝ} {u v : ℝ} (h : u ≤ v)
    (inner : Ioo u v ⊆ S) (outer : S ⊆ Icc u v) : volume.real S = v - u := by
  have fin : volume (Icc u v) ≠ ⊤ := by simp [Real.volume_Icc]
  apply le_antisymm
  · exact (measureReal_mono outer fin).trans_eq (Real.volume_real_Icc_of_le h)
  · rw [← Real.volume_real_Ioo_of_le h]
    exact measureReal_mono inner (measure_ne_top_of_subset outer fin)

/-- Endpoint conventions have no effect on the loss of length. -/
theorem interval_loss {S : Set ℝ} (conv : Convex ℝ S) (low : BddBelow S) (high : BddAbove S)
    {t : ℝ} (ht : 0 < t) :
    volume.real (S \ (fun x => x+t) ⁻¹' S) = min t (volume.real S) := by
  rcases S.eq_empty_or_nonempty with e | ne
  · simp [e,min_eq_right ht.le]
  have le := (csInf_le low ne.choose_spec).trans (le_csSup high ne.choose_spec)
  have outer : S ⊆ Icc (sInf S) (sSup S) :=
    fun _ hx => ⟨csInf_le low hx, le_csSup high hx⟩
  have inner : Ioo (sInf S) (sSup S) ⊆ S := by
    intro x hx
    obtain ⟨a,ha,ax⟩ := exists_lt_of_csInf_lt ne hx.1
    obtain ⟨b,hb,xb⟩ := exists_lt_of_lt_csSup ne hx.2
    exact conv.ordConnected.out ha hb ⟨ax.le,xb.le⟩
  rw [squeeze_length le inner outer]
  have eq : min t (sSup S - sInf S) = sSup S - max (sInf S) (sSup S - t) := by
    rcases le_total (sInf S) (sSup S - t) with h | h
    · rw [max_eq_right h,min_eq_left (by linarith),sub_sub_cancel]
    · rw [max_eq_left h,min_eq_right (by linarith)]
  rw [eq]
  apply squeeze_length (max_le le (sub_le_self _ ht.le))
  · intro x hx
    obtain ⟨lo,hi⟩ := max_lt_iff.mp hx.1
    have b := hx.2
    refine ⟨inner ⟨lo,b⟩,fun bad => ?_⟩
    have := (outer (show x + t ∈ S from bad)).2
    linarith
  · rintro x ⟨hx,ex⟩
    have h := outer hx
    refine ⟨max_le h.1 ?_,h.2⟩
    by_contra! bad
    exact ex (inner (show x+t ∈ Ioo (sInf S) (sSup S) from
      ⟨by linarith [h.1],by linarith⟩))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

@[expose] noncomputable def verticalLoss (μ : Measure V) (A : Set (V × ℝ)) (t : ℝ) : ℝ :=
  (μ.prod (volume : Measure ℝ)).real (A \ (fun x => (x.1, x.2 + t)) ⁻¹' A)

omit [FiniteDimensional ℝ V] in
theorem slice_loss (μ : Measure V) {A : Set (V × ℝ)} (hc : Convex ℝ A) (ho : IsOpen A)
    {lower upper : ℝ} (hb : ∀ y t, (y,t) ∈ A → t ∈ Icc lower upper) {t : ℝ} (ht : 0 < t) :
    verticalLoss μ A t =
      deficit (μ.restrict (Prod.fst '' A)) (fun y => volume.real (Prod.mk y ⁻¹' A)) t := by
  let U := A \ (fun x : V × ℝ => (x.1, x.2 + t)) ⁻¹' A
  have hu : MeasurableSet U := ho.measurableSet.diff
    (ho.measurableSet.preimage (measurable_fst.prodMk (measurable_snd.add_const t)))
  have fin (y : V) : volume (Prod.mk y ⁻¹' U) < ⊤ :=
    (measure_mono (show Prod.mk y ⁻¹' U ⊆ Icc lower upper from
      fun _ hx => hb _ _ hx.1)).trans_lt (by simp [Real.volume_Icc])
  change ((μ.prod (volume : Measure ℝ)) U).toReal = _
  have hd := (isOpenMap_fst A ho).measurableSet
  rw [Measure.prod_apply hu, ← integral_toReal
    (measurable_measure_prodMk_left (ν := volume) hu).aemeasurable
    (Filter.Eventually.of_forall fin),deficit,← integral_indicator hd]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  by_cases hy : y ∈ Prod.fst '' A
  · rw [indicator_of_mem hy]
    have conv : Convex ℝ (Prod.mk y ⁻¹' A) := by
      intro u hu z hz p q hp hq hpq
      have h := hc hu hz hp hq hpq
      change (p • y + q • y, p • u + q • z) ∈ A at h
      rwa [← add_smul, hpq, one_smul] at h
    exact interval_loss conv ⟨lower,fun _ hx => (hb _ _ hx).1⟩
      ⟨upper,fun _ hx => (hb _ _ hx).2⟩ ht
  · rw [indicator_of_notMem hy]
    have emp : Prod.mk y ⁻¹' U = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun z hz => hy ⟨(y,z),hz.1,rfl⟩)
    simp [emp]

/-- In split coordinates the actual translated volume has a finite part
given by the chord logarithm. One interior segment controls the error. -/
theorem vertical_expansion (μ : Measure V) [μ.IsAddHaarMeasure]
    {A : Set (V × ℝ)} (hc : Convex ℝ A) (ho : IsOpen A)
    (hf : μ (Prod.fst '' A) ≠ ⊤) {lower upper : ℝ}
    (hb : ∀ y t, (y,t) ∈ A → t ∈ Icc lower upper)
    {center : V} {lo hi : ℝ} (hr : lo < hi) (a : (center,lo) ∈ A) (b : (center,hi) ∈ A)
    {L : ℝ} (hL : 1 ≤ L) :
    let D := Prod.fst '' A
    let ℓ := fun y : V => volume.real (Prod.mk y ⁻¹' A)
    |(∫ t in Ioi (1/L), verticalLoss μ A t / t^2) - μ.real D * Real.log L -
      (∫ y in D, 1 + Real.log (ℓ y) ∂μ)| ≤
      (((Module.finrank ℝ V : ℝ) + 1) * μ.real D / (hi-lo)) / L := by
  intro D ℓ
  have : IsFiniteMeasure (μ.restrict D) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hf.lt_top⟩
  have hm : Measurable ℓ :=
    (measurable_measure_prodMk_left (ν := volume) ho.measurableSet).ennreal_toReal
  have pos : {y | 0 < ℓ y} = D := by
    ext y
    have op : IsOpen (Prod.mk y ⁻¹' A) := ho.preimage (continuous_const.prodMk continuous_id)
    have fin : volume (Prod.mk y ⁻¹' A) ≠ ⊤ :=
      measure_ne_top_of_subset (show Prod.mk y ⁻¹' A ⊆ Icc lower upper from fun _ ht => hb _ _ ht)
        (by simp [Real.volume_Icc])
    change 0 < (volume (Prod.mk y ⁻¹' A)).toReal ↔ y ∈ D
    rw [ENNReal.toReal_pos_iff, and_iff_left fin.lt_top,op.measure_pos_iff volume]
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨(y,z),hz,rfl⟩
    · rintro ⟨⟨u,z⟩,hz,rfl⟩
      exact ⟨z,hz⟩
  have hd : MeasurableSet D := (isOpenMap_fst A ho).measurableSet
  have log : IntegrableOn (fun y => Real.log (ℓ y)) {y | 0 < ℓ y} (μ.restrict D) := by
    rw [pos,IntegrableOn,Measure.restrict_restrict hd,inter_self]
    exact integrableOn_log_section_length μ hc ho hf hb hr a b
  have formula := finitePart_nonnegative_length (μ.restrict D) hm (fun _ => measureReal_nonneg) log
  rw [pos,measureReal_def,Measure.restrict_apply hd,inter_self,Measure.restrict_restrict hd,
      inter_self] at formula
  let F := deficit (μ.restrict D) ℓ
  have eq : (∫ t in Ioi (1/L), verticalLoss μ A t / t^2) = ∫ t in Ioi (1/L), F t / t^2 := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have h : 0 < t := lt_trans (by positivity : 0 < 1/L) ht
    exact congrArg (fun u : ℝ => u / t^2) (slice_loss μ hc ho hb h)
  rw [eq,← formula]
  exact section_error μ hc ho hf hb hr a b hL

end Continuum.Slicing
