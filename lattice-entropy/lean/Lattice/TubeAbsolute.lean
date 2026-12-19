module

public import Lattice.TubeSea

/-!
# Absolute shift error for smooth cuts

Long translations bound the negative part of each sampled displacement
defect. A Fourier-profile tail estimate then bounds the negative part
of the entire normalized variance error uniformly in the shift.
Since the error has mean zero, this also bounds the mean absolute error.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real UnitAddTorus
open scoped Pointwise RealInnerProductSpace
open Lattice.Crystal Lattice.Sampling Lattice.Symbol Lattice.Surface
open Lattice.Rescale Lattice.ConvexSample Lattice.Atoms Lattice.Momentum Lattice.Wrapped
open Continuum.Dilation Continuum.Cosine Continuum.Directions
open Continuum.ScaleSpectrum Continuum.SpectralBody
namespace Lattice.TubeAbsolute

variable {d : Type*} [Fintype d] [Nonempty d]

omit [Nonempty d] in
private theorem area_nonneg {L : ℝ} (p : 1 ≤ L) : 0 ≤ areaInv d L := by
  unfold areaInv
  positivity

omit [Nonempty d] in
/-- Quantitative continuum first variation in the same normalization as
the lattice displacement count. -/
theorem normalized_loss_bound (D : Set (d → ℝ))
    (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (σ : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure σ]
    {M L : ℝ} (model : Models (angular (region D)) σ M) (p : 0 < L)
    (h : d → ℤ) :
    |areaInv d L * volumeLoss (L • D) h - width σ (vec h)| ≤
      (M/L)*‖vec h‖^2 := by
  have eq : areaInv d L * volumeLoss (L • D) h =
      L * loss volume (region D) (L⁻¹ • vec h) := by
    rw [areaInv,div_mul_eq_mul_div,mul_div_assoc,normalized_loss D p h]
    congr 1
    symm
    exact Atoms.losses op.measurableSet (L⁻¹ • vec h)
  have f : volume (region D) < ⊤ :=
    (Atoms.size op.measurableSet).trans_lt bnd.measure_lt_top
  have q := Continuum.MomentLimit.bound model p (vec h)
  simpa only [Continuum.MomentLimit.error,deficit_eq (Atoms.opened op).measurableSet f,
    eq] using q

omit [Nonempty d] in
/-- A long translation trades the uniform bounded discrepancy against
the second-order continuum error, giving a quantitative lower bound. -/
theorem negative_bound (D : Set (d → ℝ)) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (σ : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure σ]
    {M H L : ℝ} (model : Models (angular (region D)) σ M) (p : 1 ≤ L)
    (A : Finset (d → ℤ)) (sampleBound : ∀ h : d → ℤ,
      |crossingDefect (L • D) A (areaInv d L) h| ≤ H)
    (h : d → ℤ) {m : ℕ} (hm : 0 < m) :
    -(crossingDefect (L • D) A (areaInv d L) h) ≤
      H / (m:ℝ) + (M/L) * ((m:ℝ)+1) * ‖vec h‖^2 := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  have area : 0 ≤ areaInv d L := area_nonneg p
  have mult : (crossings A (m • h) : ℝ) ≤ (m:ℝ)*(crossings A h:ℝ) := by
    exact_mod_cast Lattice.Amplification.crossings_multiple A h m
  have a := mul_le_mul_of_nonneg_left mult area
  rw [mul_left_comm] at a
  have sb := (abs_le.mp (sampleBound (m • h))).1
  unfold crossingDefect at sb
  have one := (abs_le.mp (normalized_loss_bound D op bnd σ model (zero_lt_one.trans_le p) h)).2
  have many := (abs_le.mp (normalized_loss_bound D op bnd σ model (zero_lt_one.trans_le p) (m • h))).1
  rw [Lattice.TubeCounting.direction_scale m h,Continuum.Directions.scale σ (vec h) mp.le,
    norm_smul_of_nonneg mp.le] at many
  have product := mul_le_mul_of_nonneg_left one mp.le
  rw [mul_sub] at product
  apply (mul_le_mul_iff_right₀ mp).mp
  unfold crossingDefect
  -- Isolate the division by m before the linear arithmetic.
  have eq : (m:ℝ) * (H / (m:ℝ) + (M/L)*((m:ℝ)+1)*‖vec h‖^2) =
      H + (M/L)*((m:ℝ)*‖vec h‖)^2 +
        (m:ℝ)*((M/L)*‖vec h‖^2) := by
    rw [mul_comm (m:ℝ),add_mul,div_mul_cancel₀ _ mp.ne']
    ring
  rw [eq]
  have lhs : (m:ℝ) * -(areaInv d L * ((crossings A h : ℝ) - volumeLoss (L • D) h)) =
      (m:ℝ)*(areaInv d L * volumeLoss (L • D) h) -
        (m:ℝ)*(areaInv d L * (crossings A h:ℝ)) := by ring
  rw [lhs]
  rw [mul_sub] at sb
  linarith only [a,sb,many,product]

omit [Nonempty d] in
/-- A scale of L^(1/4), chosen both for the amplification length and
the displacement cutoff, gives power control of the negative parts
for the bounded set of short displacements. -/
theorem short_negative (D : Set (d → ℝ)) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (σ : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure σ]
    {M H L : ℝ} (model : Models (angular (region D)) σ M) (Hpos : 0 ≤ H)
    (p : 1 ≤ L) (A : Finset (d → ℤ)) (sampleBound : ∀ h : d → ℤ,
      |crossingDefect (L • D) A (areaInv d L) h| ≤ H)
    (h : d → ℤ) (short : ‖vec h‖ ≤ L^(1/4:ℝ)) :
    -(crossingDefect (L • D) A (areaInv d L) h) ≤ (H+3*M)/L^(1/4:ℝ) := by
  let t := L^(1/4:ℝ)
  have t1 : 1 ≤ t := Real.one_le_rpow p (by positivity)
  have tp := zero_lt_one.trans_le t1
  have lp := zero_lt_one.trans_le p
  have hpow : t^4 = L := by
    unfold t
    rw [← Real.rpow_natCast,← Real.rpow_mul lp.le]
    norm_num
  let m := ⌈t⌉₊
  have mt : t ≤ (m:ℝ) := Nat.le_ceil _
  have mp : 0 < (m:ℝ) := tp.trans_le mt
  have hm : 0 < m := by exact_mod_cast mp
  have m3 : (m:ℝ)+1 ≤ 3*t := by
    have x := (Nat.ceil_lt_add_one tp.le).le
    linarith
  refine (negative_bound D op bnd σ model p A sampleBound h hm).trans ?_
  have one : H / (m:ℝ) ≤ H / t := div_le_div_of_nonneg_left Hpos tp mt
  have Mpos := model.nonneg
  have two : (M/L)*((m:ℝ)+1)*‖vec h‖^2 ≤ 3*M/t := by
    have q : (M/L)*((m:ℝ)+1)*‖vec h‖^2 ≤ (M/L)*(3*t)*t^2 := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left m3 (by positivity))
        (pow_le_pow_left₀ (norm_nonneg _) short _) (sq_nonneg _) (by positivity)
    refine q.trans_eq ?_
    rw [← hpow]
    field_simp
  rw [add_div]
  exact add_le_add one two


/-- The Gaussian tail gives a convenient bounded continuous majorant
for long-displacement errors. -/
def gaussianTail (s : ℝ) (x : EuclideanSpace ℝ d) := 1 - heat s⁻¹ x

omit [Nonempty d] in
theorem gaussianTail_range (s : ℝ) (x : EuclideanSpace ℝ d) :
    gaussianTail s x ∈ Icc 0 1 := by
  unfold gaussianTail
  exact ⟨sub_nonneg.mpr (Continuum.Cosine.le_one _ _),
    sub_le_self _ (Continuum.Cosine.positive _ _).le⟩

def tailUnit : ℝ := 1 - exp (-(1/2:ℝ))

theorem tailUnit_pos : 0 < tailUnit := by
  unfold tailUnit
  exact sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))

omit [Nonempty d] in
theorem gaussianTail_lower {s : ℝ} (sp : 0 < s) {x : EuclideanSpace ℝ d}
    (long : s ≤ ‖x‖) : tailUnit ≤ gaussianTail s x := by
  unfold tailUnit gaussianTail heat
  have w : 1 ≤ s⁻¹ ^ 2 * ‖x‖^2 := by
    have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sp.le long 2) (sq_nonneg s⁻¹)
    rw [← mul_pow,inv_mul_cancel₀ sp.ne',one_pow] at b
    exact b
  exact sub_le_sub_left (exp_le_exp.mpr (by linarith)) 1

omit [Nonempty d] in
/-- Split the displacement errors at L^(1/4). The negative parts outside
the cutoff are paid for by the Gaussian Fourier tail. -/
theorem all_negative (D : Set (d → ℝ)) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (σ : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure σ]
    {M H L : ℝ} (model : Models (angular (region D)) σ M) (Hpos : 0 ≤ H)
    (p : 1 ≤ L) (A : Finset (d → ℤ)) (sampleBound : ∀ h : d → ℤ,
      |crossingDefect (L • D) A (areaInv d L) h| ≤ H)
    (h : d → ℤ) :
    -(crossingDefect (L • D) A (areaInv d L) h) ≤
      (H+3*M)/L^(1/4:ℝ) + (H/tailUnit)*gaussianTail (L^(1/4:ℝ)) (vec h) := by
  have tp : 0 < L^(1/4:ℝ) := by positivity [zero_lt_one.trans_le p]
  have q := (gaussianTail_range (L^(1/4:ℝ)) (vec h)).1
  by_cases hs : ‖vec h‖ ≤ L^(1/4:ℝ)
  · exact (short_negative D op bnd σ model Hpos p A sampleBound h hs).trans
      (le_add_of_nonneg_right (by positivity [tailUnit_pos]))
  · have hg := gaussianTail_lower tp (le_of_not_ge hs)
    have est : H ≤ (H/tailUnit)*gaussianTail (L^(1/4:ℝ)) (vec h) := by
      calc
        _ = H/tailUnit*tailUnit := by field_simp [tailUnit_pos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity [tailUnit_pos])
    exact ((neg_le_abs _).trans ((sampleBound h).trans est)).trans
      (le_add_of_nonneg_left (by positivity [model.nonneg]))

omit [Nonempty d] in
/-- The negative part of the normalized finite variance error is uniformly
small, regardless of the shift. The proof uses the global Fourier profile
only to pay for the Gaussian tail. -/
theorem aggregate_negative (D : Set (d → ℝ)) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (σ : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure σ]
    {M H L : ℝ} (model : Models (angular (region D)) σ M) (Hpos : 0 ≤ H)
    (p : 1 ≤ L) {S : Set (UnitAddTorus d)} (m : MeasurableSet S)
    {K : ℝ} (profile : Profile (atoms S) K) {θ : d → ℝ}
    (sampleBound : ∀ h : d → ℤ,
      |crossingDefect (L • D) (sites bnd L θ) (areaInv d L) h| ≤ H) :
    -(areaInv d L * (varianceTrace (coeff (filled S)) (sites bnd L θ) -
      shiftMean (coeff (filled S)) (sites bnd L))) ≤
      ((H+3*M)*(∑' h, weight (coeff (filled S)) h) +
        (H/tailUnit)*linearCost (EuclideanSpace ℝ d) K)/L^(1/4:ℝ) := by
  let t := L^(1/4:ℝ)
  let w := weight (coeff (filled S))
  let Df := crossingDefect (L • D) (sites bnd L θ) (areaInv d L)
  let g := fun h : d → ℤ => gaussianTail t (vec h)
  have tp : 0 < t := by unfold t; positivity [zero_lt_one.trans_le p]
  have sq : Summable w := (projection m).summable
  have wp (h : d → ℤ) : 0 ≤ w h := Complex.normSq_nonneg _
  have summableD : Summable fun h => w h * Df h := by
    apply (sq.mul_right H).of_norm_bounded
    intro h
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (wp h)]
    exact mul_le_mul_of_nonneg_left (sampleBound h) (wp h)
  have summableG : Summable fun h => w h * g h := by
    refine sq.of_norm_bounded ?_
    intro h
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (wp h),
      abs_of_nonneg (gaussianTail_range t (vec h)).1]
    exact mul_le_of_le_one_right (wp h) (gaussianTail_range t (vec h)).2
  have normbound : ∀ h, -(w h * Df h) ≤
      (H+3*M)/t * w h + H/tailUnit * (w h * g h) := by
    intro h
    have r := (mul_le_mul_of_nonneg_left
      (all_negative D op bnd σ model Hpos p (sites bnd L θ) sampleBound h) (wp h))
    rw [mul_neg] at r
    exact r.trans_eq (by unfold t w g; ring)
  have pos := zero_lt_one.trans_le p
  unfold shiftMean
  rw [trace_sub_mean_eq_defect (L • D)
    (op.smul₀ pos.ne').measurableSet (bnd.smul₀ L).measure_lt_top (sites bnd L)
    (sampled bnd L) (coeff (filled S)) (hermitian _) sq (projection m).tsum_eq]
  change -(∑' h, w h * Df h) ≤ _
  rw [← tsum_neg]
  have sR : Summable fun h => (H+3*M)/t * w h + H/tailUnit * (w h * g h) :=
    (sq.mul_left _).add (summableG.mul_left _)
  refine (summableD.neg.tsum_le_tsum normbound sR).trans ?_
  rw [Summable.tsum_add (sq.mul_left _) (summableG.mul_left _),tsum_mul_left,tsum_mul_left]
  let _ : IsFiniteMeasure (atoms S) := Atoms.finite (sea m)
  have heatEq : (∑' h, w h * g h) = Continuum.HeatTransfer.tail (atoms S) t⁻¹ := by
    unfold Continuum.HeatTransfer.tail atoms
    have cont : Continuous (gaussianTail (d := d) t) := by unfold gaussianTail heat; fun_prop
    have bounded (x : EuclideanSpace ℝ d) : |gaussianTail t x| ≤ 1 := by
      rw [abs_of_nonneg (gaussianTail_range t x).1]
      exact (gaussianTail_range t x).2
    exact (Atoms.evaluate (sea m) cont bounded).symm
  have tail := Continuum.ScaleSpectrum.control profile t⁻¹ (inv_nonneg.mpr tp.le)
  rw [heatEq]
  refine (add_le_add (le_refl ((H+3*M)/t * ∑' h, w h))
    (mul_le_mul_of_nonneg_left tail (div_nonneg Hpos tailUnit_pos.le))).trans_eq ?_
  unfold t w
  ring


omit [Nonempty d] in
private theorem cell_measurable : MeasurableSet (unitCell : Set (d → ℝ)) :=
  .pi Set.countable_univ fun _ _ => measurableSet_Ico

omit [Nonempty d] in
private theorem cell_volume : volume (unitCell : Set (d → ℝ)) = 1 := by
  simp [unitCell,volume_pi,Measure.pi_pi]

omit [Nonempty d] in
/-- The finite sampled variance is integrable over the shift cell and
its ordinary real integral agrees with the exact shift mean. -/
theorem real_shift_mean (D : Set (d → ℝ)) (hD : MeasurableSet D)
    (fin : volume D < ⊤) (A : (d → ℝ) → Finset (d → ℤ))
    (sample : ∀ θ ∈ unitCell, ∀ n, n ∈ A θ ↔ latticeCast n + θ ∈ D)
    {S : Set (UnitAddTorus d)} (m : MeasurableSet S) :
    IntegrableOn (fun θ => varianceTrace (coeff (filled S)) (A θ)) unitCell ∧
      (∫ θ in unitCell, varianceTrace (coeff (filled S)) (A θ)) =
        shiftMean (coeff (filled S)) A := by
  let p := coeff (filled S)
  let f := fun θ => varianceTrace p (A θ)
  let B := fun h : d → ℤ => D \ (fun x => latticeCast h + x) ⁻¹' D
  let g := fun θ => ∑' h, weight p h * (shiftCount (B h) θ).toReal
  have sq : Summable (weight p) := (projection m).summable
  have wp (h : d → ℤ) : 0 ≤ weight p h := Complex.normSq_nonneg _
  have hB (h : d → ℤ) : MeasurableSet (B h) :=
    hD.diff (hD.preimage (measurable_const.add measurable_id))
  have meas : Measurable g := by
    apply Measurable.tsum
    intro h
    have q : Measurable (shiftCount (B h)) := by
      apply Measurable.tsum
      intro n
      exact (measurable_const.indicator (hB h)).comp (measurable_const.add measurable_id)
    exact measurable_const.mul q.ennreal_toReal
  have ae : f =ᵐ[volume.restrict unitCell] g := by
    refine (ae_restrict_mem (cell_measurable (d := d))).mono fun θ hθ => ?_
    unfold f varianceTrace g
    rw [varianceTrace_eq_crossings p (A θ) (hermitian _) sq (projection m).tsum_eq]
    refine tsum_congr fun h => ?_
    rw [shiftCount_eq_crossings D θ h (A θ) (sample θ hθ),ENNReal.toReal_natCast]
    rfl
  have fm : AEStronglyMeasurable f (volume.restrict unitCell) :=
    meas.aestronglyMeasurable.congr ae.symm
  have nn : 0 ≤ᵐ[volume.restrict unitCell] f := by
    filter_upwards [ae] with θ hθ
    rw [Pi.zero_apply,hθ]
    exact tsum_nonneg (fun h => mul_nonneg (wp h) ENNReal.toReal_nonneg)
  have shift := averaged_varianceTrace_sub_bulk D hD A sample p (hermitian _) sq
  change (∫⁻ θ in unitCell, ENNReal.ofReal (f θ - ((A θ).card : ℝ) *
      ((p 0).re - ∑' h, weight p h))) = _ at shift
  rw [(projection m).tsum_eq,sub_self] at shift
  simp only [mul_zero,sub_zero] at shift
  have intFinite : (∫⁻ θ in unitCell, ENNReal.ofReal (f θ)) < ⊤ := by
    rw [shift]
    have le : ∀ h, ENNReal.ofReal (Complex.normSq (p h)) *
        volume (B h) ≤ ENNReal.ofReal (weight p h) * volume D :=
      fun h => by
        change ENNReal.ofReal (weight p h) * volume (B h) ≤ _
        gcongr
        exact sdiff_subset
    apply ((tsum_le_tsum le).trans_lt ?_)
    rw [ENNReal.tsum_mul_right,← ENNReal.ofReal_tsum_of_nonneg wp sq]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top fin
  refine ⟨⟨fm, (hasFiniteIntegral_iff_ofReal nn).mpr intFinite⟩,?_⟩
  exact integral_eq_lintegral_of_nonneg_ae nn fm

omit [Nonempty d] in
/-- A uniform lower bound on the normalized variance discrepancy bounds
its mean absolute deviation by twice that bound. -/
theorem mean_abs_from_lower (D : Set (d → ℝ)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) {L E : ℝ} (p : 1 ≤ L)
    (Epos : 0 ≤ E) {S : Set (UnitAddTorus d)} (m : MeasurableSet S)
    (lower : ∀ θ ∈ unitCell,
      -(areaInv d L * (varianceTrace (coeff (filled S)) (sites bnd L θ) -
        shiftMean (coeff (filled S)) (sites bnd L))) ≤ E) :
    (∫ θ in unitCell, |areaInv d L *
      (varianceTrace (coeff (filled S)) (sites bnd L θ) -
        shiftMean (coeff (filled S)) (sites bnd L))|) ≤ 2*E := by
  let μ := (volume : Measure (d → ℝ)).restrict unitCell
  have muOne : μ Set.univ = 1 := by
    unfold μ
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,cell_volume]
  let _ : IsFiniteMeasure μ := ⟨by rw [muOne]; exact ENNReal.one_lt_top⟩
  let f := fun θ => varianceTrace (coeff (filled S)) (sites bnd L θ)
  let q := shiftMean (coeff (filled S)) (sites bnd L)
  let g := fun θ => areaInv d L * (f θ - q)
  have pos := zero_lt_one.trans_le p
  obtain ⟨fi,avg⟩ := real_shift_mean (L • D) (op.smul₀ pos.ne').measurableSet
    (bnd.smul₀ L).measure_lt_top (sites bnd L) (sampled bnd L) m
  have gi : Integrable g μ := (fi.sub (integrable_const q)).const_mul _
  have zero : (∫ θ, g θ ∂μ) = 0 := by
    unfold g
    rw [integral_const_mul,integral_sub fi (integrable_const q),integral_const,
      smul_eq_mul,show μ.real univ = 1 by simp [Measure.real,muOne],one_mul]
    change areaInv d L * ((∫ θ in unitCell, f θ) - q) = _
    rw [show (∫ θ in unitCell, f θ) = q from avg,sub_self,mul_zero]
  change (∫ θ, |g θ| ∂μ) ≤ 2*E
  have h : ∀ᵐ θ ∂μ, |g θ| ≤ g θ + 2*E := by
    refine (ae_restrict_mem (cell_measurable (d := d))).mono fun θ hθ => ?_
    have h := lower θ hθ
    change -g θ ≤ E at h
    rw [abs_le]
    constructor <;> linarith
  calc
    _ ≤ ∫ θ, g θ + 2*E ∂μ := integral_mono_ae gi.abs (gi.add (integrable_const _)) h
    _ = _ := by rw [integral_add gi (integrable_const _),zero,integral_const,smul_eq_mul,
      show μ.real univ = 1 by simp [Measure.real,muOne],one_mul,zero_add]


/-- The mean absolute sampling error has a power bound for every smooth
bounded open spatial region. In particular, no finite-line-section
hypothesis and no pointwise convergence of shifts is required. -/
theorem smooth_absolute_sampling (D : Set (d → ℝ)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (smooth : Continuum.GraphWindow.Smooth (region D))
    (σ : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure σ]
    {M : ℝ} (model : Models (angular (region D)) σ M)
    {S : Set (UnitAddTorus d)} (m : MeasurableSet S)
    {K : ℝ} (profile : Profile (atoms S) K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      (∫ θ in unitCell, |areaInv d L *
        (varianceTrace (coeff (filled S)) (sites bnd L θ) -
          shiftMean (coeff (filled S)) (sites bnd L))|) ≤ C/L^(1/4:ℝ) := by
  obtain ⟨H,hH⟩ := Lattice.TubeCounting.smooth_bound D op bnd smooth
  let B := (max H 0 + 3*M)*(∑' h, weight (coeff (filled S)) h) +
    (max H 0/tailUnit)*linearCost (EuclideanSpace ℝ d) K
  have nn : 0 ≤ B := by
    unfold B linearCost
    refine add_nonneg (mul_nonneg (by positivity [model.nonneg])
      (tsum_nonneg (fun _ => Complex.normSq_nonneg _))) ?_
    exact mul_nonneg (div_nonneg (le_max_right _ _) tailUnit_pos.le)
      (mul_nonneg profile.nonneg (integral_nonneg (fun _ => norm_nonneg _)))
  refine ⟨2*B,by positivity,fun L p => ?_⟩
  have pos := zero_lt_one.trans_le p
  have t : 0 < L^(1/4:ℝ) := by positivity
  refine (mean_abs_from_lower D op bnd p (E := B/L^(1/4:ℝ))
    (div_nonneg nn t.le) m ?_).trans_eq (by ring)
  intro θ ht
  exact aggregate_negative D op bnd σ model (le_max_right H 0) p m profile
    (fun h => (hH L p θ ht h).trans (le_max_left _ _))

omit [Nonempty d] in
/-- The shift mean equals the thermal bulk-subtracted mean when the
occupation is a Fermi projector. -/
theorem projector_mean_eq (S : Set (UnitAddTorus d))
    (A : (d → ℝ) → Finset (d → ℤ)) :
    Surface.average (filled S) A = shiftMean (coeff (filled S)) A := by
  have e (B : Finset (d → ℤ)) : excess (filled S) B = varianceTrace (coeff (filled S)) B := by
    simp [excess,Lattice.Cooling.empty_bulk]
  simp only [Surface.average,e,shiftMean]

/-- The exact geometric two-term formula has a power error in mean
absolute deviation over shifts, even for nonconvex smooth cuts. -/
theorem smooth_geometric_absolute (D : Set (d → ℝ)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (smooth : Continuum.GraphWindow.Smooth (region D))
    (σ τ : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure σ] [IsFiniteMeasure τ]
    {M : ℝ} (model : Models (angular (region D)) σ M)
    {S : Set (UnitAddTorus d)} (m : MeasurableSet S)
    {K : ℝ} (profile : Profile (atoms S) K)
    (proj : Continuum.GeometricExpansion.Projection (Lattice.VarianceArea.periodic S) τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      (∫ θ in unitCell, |areaInv d L * varianceTrace (coeff (filled S)) (sites bnd L θ) -
        (Continuum.GeometricExpansion.leading τ σ * log L +
          Lattice.VarianceArea.coefficient D S σ τ)|) ≤ C/L^(1/4:ℝ) := by
  obtain ⟨Ca,na,ha⟩ := smooth_absolute_sampling D op bnd smooth σ model m profile
  obtain ⟨Cb,nb,hb⟩ := Lattice.TubeExpansion.averaged_of_model op bnd m profile model proj
  refine ⟨Ca+Cb,add_nonneg na nb,fun L p => ?_⟩
  let μ := (volume : Measure (d → ℝ)).restrict unitCell
  have muOne : μ Set.univ = 1 := by
    unfold μ
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,cell_volume]
  let _ : IsFiniteMeasure μ := ⟨by rw [muOne]; exact ENNReal.one_lt_top⟩
  let f := fun θ => varianceTrace (coeff (filled S)) (sites bnd L θ)
  let q := shiftMean (coeff (filled S)) (sites bnd L)
  let P := Continuum.GeometricExpansion.leading τ σ * log L +
          Lattice.VarianceArea.coefficient D S σ τ
  let g := fun θ => areaInv d L * (f θ-q)
  let err := fun θ => areaInv d L*f θ-P
  let E := |areaInv d L*q-P|
  have pos := zero_lt_one.trans_le p
  obtain ⟨fi,_⟩ := real_shift_mean (L • D) (op.smul₀ pos.ne').measurableSet
    (bnd.smul₀ L).measure_lt_top (sites bnd L) (sampled bnd L) m
  have gi : Integrable g μ := (fi.sub (integrable_const q)).const_mul _
  have ei : Integrable err μ := (fi.const_mul _).sub (integrable_const P)
  have tri : ∀ θ, |err θ| ≤ |g θ| + E := by
    intro θ
    have v : err θ = g θ + (areaInv d L*q-P) := by unfold err g; ring
    rw [v]
    exact abs_add_le _ _
  have hmean : E ≤ Cb / L^(1/3:ℝ) := by
    unfold E q P
    rw [← projector_mean_eq]
    exact hb L p
  have hrate : Cb / L^(1/3:ℝ) ≤ Cb / L^(1/4:ℝ) :=
    div_le_div_of_nonneg_left nb (by positivity)
      (Real.rpow_le_rpow_of_exponent_le p (by norm_num))
  change (∫ θ, |err θ| ∂μ) ≤ _
  calc
    _ ≤ ∫ θ, |g θ| + E ∂μ := integral_mono ei.abs (gi.abs.add (integrable_const E)) tri
    _ = (∫ θ, |g θ| ∂μ)+E := by
      rw [integral_add gi.abs (integrable_const _),integral_const,smul_eq_mul,
        show μ.real univ = 1 by simp [Measure.real,muOne],one_mul]
    _ ≤ Ca/L^(1/4:ℝ)+Cb/L^(1/4:ℝ) := add_le_add (ha L p) (hmean.trans hrate)
    _ = _ := by ring

/-- Complete zero-temperature mean-absolute two-term formula for smooth
spatial and momentum cuts, each allowed to be nonconvex. The sea must
have a positive margin from the edges of the period cell. Both normal
measures and the required momentum profile are constructed from the
smooth graph boundaries. The remainder is O(L^(-1/4)) on the area scale. -/
theorem smooth_sea_absolute {D Γ : Set (d → ℝ)} {b : d → ℝ} {r : ℝ}
    (opD : IsOpen D) (bdD : Bornology.IsBounded D)
    (smD : Continuum.GraphWindow.Smooth (region D))
    (interior : Interior b Γ r) (hr : 0 < r) (opΓ : IsOpen Γ)
    (bdΓ : Bornology.IsBounded Γ) (smΓ : Continuum.GraphWindow.Smooth (region Γ)) :
    ∃ ρ σ : Measure (Sphere (EuclideanSpace ℝ d)), IsFiniteMeasure ρ ∧ IsFiniteMeasure σ ∧
      (∃ M, Models (angular (region Γ)) ρ M) ∧ (∃ M, Models (angular (region D)) σ M) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
        (∫ θ in unitCell, |areaInv d L *
          varianceTrace (coeff (filled (block b Γ))) (sites bdD L θ) -
          (Continuum.GeometricExpansion.leading (Lattice.TubeSea.angularNormals ρ) σ * log L +
            Lattice.VarianceArea.coefficient D (block b Γ) σ
              (Lattice.TubeSea.angularNormals ρ))|) ≤ C/L^(1/4:ℝ) := by
  obtain ⟨ρ,fp,mρ,⟨K,hK⟩,proj⟩ :=
    Lattice.TubeSea.profile_and_projection interior hr opΓ bdΓ smΓ
  let _ : IsFiniteMeasure ρ := fp
  obtain ⟨σ,fs,M,hM⟩ := Lattice.TubeExpansion.smooth_model opD bdD smD
  let _ : IsFiniteMeasure σ := fs
  exact ⟨ρ,σ,fp,fs,mρ,⟨M,hM⟩,
    smooth_geometric_absolute D opD bdD smD σ (Lattice.TubeSea.angularNormals ρ) hM
      (Wrapped.measurable b opΓ.measurableSet) hK proj⟩

#print axioms smooth_absolute_sampling
#print axioms smooth_geometric_absolute
#print axioms smooth_sea_absolute
#print axioms real_shift_mean
#print axioms mean_abs_from_lower
#print axioms aggregate_negative
#print axioms normalized_loss_bound
#print axioms negative_bound
#print axioms short_negative

end Lattice.TubeAbsolute
