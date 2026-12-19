module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Variance across a finite lattice cut

The finite variance trace is computed from the squared hopping coefficients
that cross the cut. A second result passes from these coefficients to a
limit of weighted crossing defects.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace Lattice.Crystal
section Cut

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The compressed convolution matrix on a finite sample. -/
def compression (p : G → ℂ) (A : Finset G) : Matrix A A ℂ :=
  fun i j => p (j.1 - i.1)

/-- The crossing count for a displacement in the ambient group. -/
def crossings (A : Finset G) (h : G) : ℕ :=
  (A.filter fun i => i + h ∉ A).card

omit [DecidableEq G] in
private lemma squareEntry (p : G → ℂ) (A : Finset G)
    (sym : ∀ h, p (-h) = star (p h)) (i j : A) :
    (compression p A i j * compression p A j i).re =
      Complex.normSq (p (j.1 - i.1)) := by
  change (p (j.1 - i.1) * p (i.1 - j.1)).re = _
  have h := sym (j.1 - i.1)
  rw [neg_sub] at h
  rw [h]
  change (p (j.1 - i.1) * (starRingEnd ℂ) (p (j.1 - i.1))).re = _
  rw [Complex.mul_conj]
  simp

omit [DecidableEq G] in
/-- The real trace of the variance polynomial of the compression at zero
temperature equals the normalized diagonal minus the mass that stays in
the sample. This identity uses only Hermitian symmetry of the kernel. -/
theorem varianceTrace_eq (p : G → ℂ) (A : Finset G)
    (sym : ∀ h, p (-h) = star (p h)) :
    (Matrix.trace (compression p A - compression p A * compression p A)).re =
      ∑ i ∈ A, ((p 0).re - ∑ j ∈ A, Complex.normSq (p (j - i))) := by
  rw [Matrix.trace, Complex.re_sum]
  rw [← Finset.sum_coe_sort A]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, Matrix.sub_apply, Complex.sub_re, Matrix.mul_apply, Complex.re_sum]
  rw [show compression p A i i = p 0 by simp [compression], ← Finset.sum_coe_sort A]
  rw [Finset.sum_congr rfl (fun j _ => squareEntry p A sym i j)]

/-- The finite sum for the mass that remains inside a cut can be expressed
as a sum over the finite set of displacements reachable from a site. -/
private theorem sum_inside {w : G → ℝ} (A : Finset G) (i : G) :
    (∑ j ∈ A, w (j - i)) = ∑ h ∈ A.image (fun j => j - i), w h := by
  symm
  apply Finset.sum_image
  intro x _ y _ h
  exact sub_left_injective h

private theorem translated_mem (A : Finset G) (i h : G) :
    h ∈ A.image (fun j => j - i) ↔ i + h ∈ A := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simpa [add_comm i j, add_sub_assoc, add_left_comm i j] using hj
  · intro h₀
    exact ⟨i + h, h₀, by abel⟩

/-- After subtracting the bulk variance per site, the one-sided variance
trace is exactly the weighted sum over crossing displacements. The identity
applies at any temperature. At zero temperature the bulk term vanishes
by the projection normalization. -/
theorem varianceTrace_sub_bulk_eq_crossings (p : G → ℂ) (A : Finset G)
    (sym : ∀ h, p (-h) = star (p h))
    (sqSummable : Summable fun h => Complex.normSq (p h)) :
    (Matrix.trace (compression p A - compression p A * compression p A)).re -
        (A.card : ℝ) * ((p 0).re - ∑' h, Complex.normSq (p h)) =
      ∑' h, Complex.normSq (p h) * (crossings A h : ℝ) := by
  rw [varianceTrace_eq p A sym]
  conv_lhs =>
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
  simp_rw [sub_sub_sub_cancel_left]
  have leaving : ∀ i : G, (∑' h, Complex.normSq (p h)) -
        (∑ h ∈ A.image fun j => j - i, Complex.normSq (p h)) =
      ∑' h : G, if i + h ∉ A then Complex.normSq (p h) else 0 := by
    intro i
    let stays : Finset G := A.image fun j => j - i
    let w := fun h : G => Complex.normSq (p h)
    have hs := (sqSummable.sum_add_tsum_compl (s := stays))
    change (∑' h, w h) - (∑ h ∈ stays, w h) = _
    rw [show (∑' h, w h) = (∑ h ∈ stays, w h) + (∑' h : ((↑stays : Set G)ᶜ : Set G), w h)
      from hs.symm, add_sub_cancel_left, tsum_subtype]
    congr 1
    funext h
    simp only [Set.indicator, Set.mem_compl_iff, Finset.mem_coe, stays, translated_mem, w]
  have rows :
      (∑ i ∈ A, ((∑' h, Complex.normSq (p h)) - ∑ j ∈ A, Complex.normSq (p (j - i)))) =
        ∑ i ∈ A, (∑' h, if i + h ∉ A then Complex.normSq (p h) else 0) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [sum_inside (w := fun h => Complex.normSq (p h)) A i, leaving]
  rw [rows, ← Summable.tsum_finsetSum]
  · congr 1
    funext h
    rw [crossings, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  · intro i _
    exact sqSummable.of_norm_bounded (g := fun h => Complex.normSq (p h)) fun h => by
      split <;> simp [Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_nonneg]

/-- The variance trace for a projected kernel has no bulk subtraction. -/
theorem varianceTrace_eq_crossings (p : G → ℂ) (A : Finset G)
    (sym : ∀ h, p (-h) = star (p h))
    (sqSummable : Summable fun h => Complex.normSq (p h))
    (projection_norm : (∑' h, Complex.normSq (p h)) = (p 0).re) :
    (Matrix.trace (compression p A - compression p A * compression p A)).re =
      ∑' h, Complex.normSq (p h) * (crossings A h : ℝ) := by
  simpa [projection_norm] using varianceTrace_sub_bulk_eq_crossings p A sym sqSummable

end Cut

section WeightedLimit

variable {ι α : Type*} {l : Filter α}

/-- A summable bound allows the crossing-defect limit to pass through
the displacement sum in the variance formula. -/
theorem weightedDefect_tendsto {d : α → ι → ℝ} {d₀ bound : ι → ℝ}
    (summableBound : Summable bound)
    (bounded : ∀ n h, |d n h| ≤ bound h)
    (limits : ∀ h, Tendsto (fun n => d n h) l (𝓝 (d₀ h))) :
    Tendsto (fun n => ∑' h, d n h) l (𝓝 (∑' h, d₀ h)) := by
  apply tendsto_tsum_of_dominated_convergence summableBound limits
  exact Filter.Eventually.of_forall fun n h => by
    simpa only [Real.norm_eq_abs] using bounded n h

private theorem defectSummable {d bound : ι → ℝ}
    (summableBound : Summable bound) (bounded : ∀ h, |d h| ≤ bound h) :
    Summable d :=
  summableBound.of_norm_bounded (by simpa only [Real.norm_eq_abs] using bounded)

/-- A sum of crossing defects tends to zero precisely when each weighted
defect does, assuming a summable bound and vanishing negative parts.
The negative parts allow finite samples to have signed discrepancies. -/
theorem defect_tendsto_zero_iff {d : α → ι → ℝ} {bound : ι → ℝ}
    (summableBound : Summable bound)
    (bounded : ∀ n h, |d n h| ≤ bound h)
    (negative : ∀ h, Tendsto (fun n => max (-(d n h)) 0) l (𝓝 0)) :
    Tendsto (fun n => ∑' h, d n h) l (𝓝 0) ↔
      ∀ h, Tendsto (fun n => d n h) l (𝓝 0) := by
  let neg := fun n h => max (-(d n h)) 0
  let pos := fun n h => max (d n h) 0
  have negBound : ∀ n h, |neg n h| ≤ bound h := by
    intro n h
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs _ |>.trans (bounded n h))
       ((abs_nonneg _).trans (bounded n h))
  have eq : ∀ n h, pos n h = d n h + neg n h := by
    intro n h
    simp only [pos, neg]
    by_cases h₀ : 0 ≤ d n h
    · rw [max_eq_left h₀, max_eq_right (neg_nonpos.mpr h₀), add_zero]
    · rw [max_eq_right (le_of_not_ge h₀), max_eq_left (neg_nonneg.mpr (le_of_not_ge h₀)),
        add_neg_cancel]
  have posSum : ∀ n, Summable (pos n) := by
    intro n
    rw [show pos n = (fun h => d n h + neg n h) from funext (eq n)]
    exact (defectSummable summableBound (bounded n)).add
      (defectSummable summableBound (negBound n))
  have negSumLimit : Tendsto (fun n => ∑' h, neg n h) l (𝓝 0) := by
    simpa only [tsum_zero] using weightedDefect_tendsto summableBound negBound negative
  constructor
  · intro sumLimit h
    have posSumLimit : Tendsto (fun n => ∑' h, pos n h) l (𝓝 0) := by
      have positiveTsum : ∀ n, (∑' h, pos n h) = (∑' h, d n h) + (∑' h, neg n h) := by
        intro n
        simp_rw [eq n]
        exact Summable.tsum_add (defectSummable summableBound (bounded n))
          (defectSummable summableBound (negBound n))
      simp_rw [positiveTsum]
      simpa only [add_zero] using sumLimit.add negSumLimit
    have posLimit : Tendsto (fun n => pos n h) l (𝓝 0) :=
      squeeze_zero (fun _ => le_max_right _ _)
        (fun n => (posSum n).le_tsum h (fun _ _ => le_max_right _ _)) posSumLimit
    have diff : ∀ n, d n h = pos n h - neg n h := fun n => by rw [eq, add_sub_cancel_right]
    simp_rw [diff]
    simpa only [sub_zero] using posLimit.sub (negative h)
  · intro limits
    simpa only [tsum_zero] using weightedDefect_tendsto summableBound bounded limits


/-- The displacement criterion in unweighted coordinates. Only indices with
nonzero hopping weight must converge. In the lattice application the weight
is the squared modulus of the Fourier coefficient. -/
theorem weightedDefect_tendsto_zero_iff {e : α → ι → ℝ} {w bound : ι → ℝ}
    (nonnegativeWeight : ∀ h, 0 ≤ w h)
    (summableBound : Summable bound)
    (bounded : ∀ n h, |w h * e n h| ≤ bound h)
    (negative : ∀ h, Tendsto (fun n => max (-(e n h)) 0) l (𝓝 0)) :
    Tendsto (fun n => ∑' h, w h * e n h) l (𝓝 0) ↔
      ∀ h, w h ≠ 0 → Tendsto (fun n => e n h) l (𝓝 0) := by
  have weightedNegative : ∀ h, Tendsto (fun n => max (-(w h * e n h)) 0) l (𝓝 0) := by
    intro h
    have eq : ∀ n, max (-(w h * e n h)) 0 = w h * max (-(e n h)) 0 := by
      intro n
      rw [mul_max_of_nonneg _ _ (nonnegativeWeight h), mul_zero, mul_neg]
    simp_rw [eq]
    simpa using (negative h).const_mul (w h)
  rw [defect_tendsto_zero_iff summableBound bounded weightedNegative]
  constructor
  · intro lim h hh
    have hh' := (lim h).const_mul (w h)⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ hh, one_mul, mul_zero] using hh'
  · intro lim h
    by_cases hh : w h = 0
    · simpa only [hh, zero_mul] using (tendsto_const_nhds : Tendsto (fun _ : α => (0 : ℝ)) l (𝓝 0))
    · simpa using (lim h hh).const_mul (w h)


end WeightedLimit

section Shift

open MeasureTheory Set

variable {ι : Type*} [Fintype ι]

/-- Componentwise embedding of the integer lattice. -/
def latticeCast : (ι → ℤ) →+ (ι → ℝ) where
  toFun n i := n i
  map_zero' := by ext; simp
  map_add' n m := by ext; simp

/-- The half-open cell over which the sampling shift is uniform. -/
def unitCell : Set (ι → ℝ) := Set.pi Set.univ fun _ => Set.Ico 0 1

local instance latticeAddAction : AddAction (ι → ℤ) (ι → ℝ) :=
  AddAction.compHom _ latticeCast

local instance latticeMeasurableTranslation :
    MeasurableConstVAdd (ι → ℤ) (ι → ℝ) where
  measurable_const_vadd _n := measurable_const.add measurable_id

local instance latticeTranslationInvariant :
    VAddInvariantMeasure (ι → ℤ) (ι → ℝ) (volume : Measure (ι → ℝ)) where
  measure_preimage_vadd n _S hS :=
    (measurePreserving_add_left volume (latticeCast n)).measure_preimage hS.nullMeasurableSet

private theorem unitCell_domain :
    IsAddFundamentalDomain (ι → ℤ) (unitCell : Set (ι → ℝ)) := by
  apply IsAddFundamentalDomain.mk'
  · exact (MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico).nullMeasurableSet
  · intro x
    refine ⟨fun i => -⌊x i⌋, ?_, ?_⟩
    · intro i _
      change ((↑(-⌊x i⌋) : ℝ) + x i) ∈ Set.Ico 0 1
      rw [Int.cast_neg, neg_add_eq_sub]
      exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add.mpr (by rw [add_comm]; exact Int.lt_floor_add_one _)⟩
    · intro m hm
      funext i
      have hv := hm i (Set.mem_univ i)
      change ((↑(m i) : ℝ) + x i) ∈ Set.Ico 0 1 at hv
      have hf := Int.floor_eq_zero_iff.mpr hv
      rw [add_comm, Int.floor_add_intCast] at hf
      exact eq_neg_of_add_eq_zero_right hf

/-- Number of sampled lattice points in a measurable set, written in the
extended nonnegative reals so the definition also permits infinite counts. -/
def shiftCount (S : Set (ι → ℝ)) (θ : ι → ℝ) : ENNReal :=
  ∑' n : ι → ℤ, S.indicator (fun _ => 1) (latticeCast n + θ)

/-- Averaging a sampled count over the uniform shift recovers the exact
volume. The half-open cells form a fundamental domain in every finite
dimension. -/
theorem shiftCount_integral (S : Set (ι → ℝ)) (hS : MeasurableSet S) :
    (∫⁻ θ in unitCell, shiftCount S θ) = volume S := by
  simp only [shiftCount]
  rw [lintegral_tsum]
  · have hvol := ((unitCell_domain (ι := ι)).lintegral_eq_tsum''
      (S.indicator (fun _ => 1))).symm
    rw [lintegral_indicator_const hS, one_mul] at hvol
    convert hvol using 2
    rfl
  · intro n
    exact ((measurable_const.indicator hS).comp (measurable_const.add measurable_id)).aemeasurable

/-- Exact shift-averaged displacement count. The set on the right consists
of the points in the region whose translate by the displacement leaves it. -/
theorem shiftCrossings_integral (S : Set (ι → ℝ)) (hS : MeasurableSet S) (h : ι → ℤ) :
    (∫⁻ θ in unitCell, shiftCount (S \ (fun x => latticeCast h + x) ⁻¹' S) θ) =
      volume (S \ (fun x => latticeCast h + x) ⁻¹' S) :=
  shiftCount_integral _ (hS.diff ((measurable_const.add measurable_id) hS))

/-- The count under the lower integral agrees with the finite crossing count
whenever the finite set samples the region exactly. -/
theorem shiftCount_eq_crossings (S : Set (ι → ℝ)) (θ : ι → ℝ) (h : ι → ℤ)
    (A : Finset (ι → ℤ)) (sample : ∀ n, n ∈ A ↔ latticeCast n + θ ∈ S) :
    shiftCount (S \ (fun x => latticeCast h + x) ⁻¹' S) θ =
      (crossings A h : ENNReal) := by
  classical
  let hits := A.filter fun n => n + h ∉ A
  have iff_hits : ∀ n, latticeCast n + θ ∈ (S \ (fun x => latticeCast h + x) ⁻¹' S) ↔
      n ∈ hits := by
    intro n
    rw [Set.mem_sdiff, Set.mem_preimage, ← sample, Finset.mem_filter, sample (n+h)]
    rw [map_add, ← add_assoc (latticeCast h), add_comm (latticeCast h) (latticeCast n)]
  unfold shiftCount
  rw [tsum_eq_sum (s := hits)]
  · have sumOnHits : (∑ n ∈ hits,
        (S \ (fun x => latticeCast h + x) ⁻¹' S).indicator (fun _ => (1 : ENNReal))
          (latticeCast n + θ)) = ∑ _ ∈ hits, (1 : ENNReal) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      exact Set.indicator_of_mem ((iff_hits n).2 hn) _
    simpa [crossings, hits] using sumOnHits
  · intro n hn
    simp [Set.indicator, iff_hits, hn]

/-- Exact shift average of crossing counts for an explicit family of finite
samples. The sampling hypothesis determines each finite set on the unit cell. -/
theorem finiteCrossings_integral (S : Set (ι → ℝ)) (hS : MeasurableSet S)
    (A : (ι → ℝ) → Finset (ι → ℤ))
    (sample : ∀ θ ∈ unitCell, ∀ n, n ∈ A θ ↔ latticeCast n + θ ∈ S)
    (h : ι → ℤ) :
    (∫⁻ θ in unitCell, (crossings (A θ) h : ENNReal)) =
      volume (S \ (fun x => latticeCast h + x) ⁻¹' S) := by
  refine Eq.trans (setLIntegral_congr_fun ?_ ?_) (shiftCrossings_integral S hS h)
  · exact .pi Set.countable_univ fun _ _ => measurableSet_Ico
  · intro θ hθ
    exact (shiftCount_eq_crossings S θ h (A θ) (sample θ hθ)).symm



/-- Shift average of the variance trace with its bulk term removed. The
Fourier kernel's symmetry and square summability are the only spectral
inputs. Each term on the right is a squared hopping coefficient times
the volume that leaves the region under the corresponding translation. -/
theorem averaged_varianceTrace_sub_bulk (S : Set (ι → ℝ)) (hS : MeasurableSet S)
    (A : (ι → ℝ) → Finset (ι → ℤ))
    (sample : ∀ θ ∈ unitCell, ∀ n, n ∈ A θ ↔ latticeCast n + θ ∈ S)
    (p : (ι → ℤ) → ℂ) (sym : ∀ h, p (-h) = star (p h))
    (sqSummable : Summable fun h => Complex.normSq (p h)) :
    (∫⁻ θ in unitCell, ENNReal.ofReal
      ((Matrix.trace (compression p (A θ) - compression p (A θ) * compression p (A θ))).re -
        ((A θ).card : ℝ) * ((p 0).re - ∑' h, Complex.normSq (p h)))) =
      ∑' h, ENNReal.ofReal (Complex.normSq (p h)) *
        volume (S \ (fun x => latticeCast h + x) ⁻¹' S) := by
  classical
  let B := fun h => S \ (fun x => latticeCast h + x) ⁻¹' S
  let w := fun h => Complex.normSq (p h)
  have hB : ∀ h, MeasurableSet (B h) := fun _ =>
    hS.diff ((measurable_const.add measurable_id) hS)
  have hC : ∀ h, Measurable (shiftCount (B h)) := fun h => by
    apply Measurable.tsum
    intro n
    exact (measurable_const.indicator (hB h)).comp (measurable_const.add measurable_id)
  have hcell : MeasurableSet (unitCell : Set (ι → ℝ)) :=
    .pi Set.countable_univ fun _ _ => measurableSet_Ico
  trans (∫⁻ θ in unitCell, ∑' h, ENNReal.ofReal (w h) * shiftCount (B h) θ)
  · apply setLIntegral_congr_fun hcell
    intro θ hθ
    dsimp only
    rw [varianceTrace_sub_bulk_eq_crossings p (A θ) sym sqSummable]
    have hw : Summable fun h => w h * (crossings (A θ) h : ℝ) := by
      apply (sqSummable.mul_right ((A θ).card : ℝ)).of_norm_bounded
      intro h
      have hcard : crossings (A θ) h ≤ (A θ).card := Finset.card_filter_le _ _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Complex.normSq_nonneg _) (by positivity))]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (Complex.normSq_nonneg _)
    rw [ENNReal.ofReal_tsum_of_nonneg (fun h => mul_nonneg (Complex.normSq_nonneg _) (by positivity)) hw]
    congr 1
    funext h
    rw [shiftCount_eq_crossings S θ h (A θ) (sample θ hθ), ENNReal.ofReal_mul (Complex.normSq_nonneg _)]
    simp [w]
  · rw [lintegral_tsum]
    · congr 1
      funext h
      rw [lintegral_const_mul _ (hC h), shiftCrossings_integral S hS h]
    · intro h
      exact (measurable_const.mul (hC h)).aemeasurable



/-- The unit shift cell carries total Lebesgue mass one. -/
theorem unitCell_volume : volume (unitCell : Set (ι → ℝ)) = 1 := by
  rw [unitCell, Real.volume_pi_Ico (a := fun _ => 0) (b := fun _ => 1)]
  simp

/-- A bounded region has a single finite set of candidate lattice sites for
all shifts in the unit cell. Filtering that set gives the exact sample. -/
theorem finiteSamples_of_bounded (S : Set (ι → ℝ)) (bounded : Bornology.IsBounded S) :
    ∃ A : (ι → ℝ) → Finset (ι → ℤ),
      ∀ θ ∈ unitCell, ∀ n, n ∈ A θ ↔ latticeCast n + θ ∈ S := by
  classical
  have hb : ∀ i : ι, ∃ r : ℝ, ∀ x ∈ ((fun f : ι → ℝ => f i) '' S), ‖x‖ ≤ r :=
    fun i => isBounded_iff_forall_norm_le.mp (bounded.image_eval i)
  choose r hr using hb
  let m : ι → ℤ := fun i => ⌈r i+1⌉
  let box : Finset (ι → ℤ) := Fintype.piFinset fun i => Finset.Icc (-m i) (m i)
  refine ⟨fun θ => box.filter fun n => latticeCast n + θ ∈ S, ?_⟩
  intro θ hθ n
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  intro hn
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hcoord := hr i ((latticeCast n + θ) i) ⟨latticeCast n + θ, hn, rfl⟩
  change ‖(n i : ℝ) + θ i‖ ≤ r i at hcoord
  rw [Real.norm_eq_abs, abs_le] at hcoord
  have hcell := hθ i (Set.mem_univ i)
  rcases hcell with ⟨lo, hi⟩
  have hm : r i + 1 ≤ (m i : ℝ) := Int.le_ceil _
  exact ⟨by exact_mod_cast (show -(m i : ℝ) ≤ (n i : ℝ) by linarith [hcoord.1]),
    by exact_mod_cast (show (n i : ℝ) ≤ (m i : ℝ) by linarith [hcoord.2])⟩


end Shift


/-- For order two, the entropy test is bounded above and below by fixed
multiples of the variance test on the entire spectral interval. -/
theorem renyiTwo_bounds (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    2 * (x * (1 - x)) ≤ -Real.log (x ^ 2 + (1 - x) ^ 2) ∧
      -Real.log (x ^ 2 + (1 - x) ^ 2) ≤ 4 * (x * (1 - x)) := by
  let y := x ^ 2 + (1 - x) ^ 2
  have hy : 1/2 ≤ y := by dsimp [y]; nlinarith [sq_nonneg (x - 1/2)]
  have yPos : 0 < y := by linarith
  have yLe : y ≤ 1 := by dsimp [y]; nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  change 2 * (x * (1 - x)) ≤ -Real.log y ∧ -Real.log y ≤ 4 * (x * (1 - x))
  have identity : 1 - y = 2 * (x * (1 - x)) := by dsimp [y]; ring
  constructor
  · linarith [Real.log_le_sub_one_of_pos yPos]
  · have invLog := Real.log_le_sub_one_of_pos (inv_pos.mpr yPos)
    rw [Real.log_inv] at invLog
    have invDiff : y⁻¹ - 1 = (1 - y) / y := by field_simp
    have frac : (1 - y) / y ≤ 2 * (1 - y) := by
      rw [div_le_iff₀ yPos]
      nlinarith [mul_nonneg (sub_nonneg.mpr yLe) (show 0 ≤ 2*y - 1 by linarith)]
    linarith [invLog.trans (invDiff ▸ frac)]

#print axioms finiteSamples_of_bounded
#print axioms shiftCrossings_integral
#print axioms finiteCrossings_integral
#print axioms averaged_varianceTrace_sub_bulk
#print axioms varianceTrace_sub_bulk_eq_crossings
#print axioms varianceTrace_eq_crossings
#print axioms weightedDefect_tendsto
#print axioms defect_tendsto_zero_iff
#print axioms weightedDefect_tendsto_zero_iff
#print axioms renyiTwo_bounds

end Lattice.Crystal
