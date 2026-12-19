module

public import Lattice.Crystal

/-!
# Variance and projected translations

Connect the variance trace and its shift average to the weighted
displacement criterion. The convergence hypotheses remain explicit.
-/

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set

namespace Lattice.Sampling

variable {ι : Type*} [Fintype ι]

/-- The squared magnitude of the hopping coefficient. -/
def weight (p : (ι → ℤ) → ℂ) (h : ι → ℤ) : ℝ := Complex.normSq (p h)

/-- Real finite variance trace. For a zero-temperature projection there is
no bulk contribution, by the stated normalization of the kernel. -/
def varianceTrace (p : (ι → ℤ) → ℂ) (A : Finset (ι → ℤ)) : ℝ :=
  (Matrix.trace (Crystal.compression p A -
    Crystal.compression p A * Crystal.compression p A)).re

/-- Real-volume deficit for a lattice displacement. -/
def volumeLoss (S : Set (ι → ℝ)) (h : ι → ℤ) : ℝ :=
  (volume (S \ (fun x => Crystal.latticeCast h + x) ⁻¹' S)).toReal

private theorem volumeLoss_nonneg (S : Set (ι → ℝ)) (h : ι → ℤ) :
    0 ≤ volumeLoss S h := ENNReal.toReal_nonneg

/-- Exact real form of the shift-averaged variance for a finite-volume
region and a zero-temperature projection kernel. -/
theorem shiftMean_eq_translation_sum (S : Set (ι → ℝ)) (hS : MeasurableSet S)
    (finiteVolume : volume S < ⊤) (A : (ι → ℝ) → Finset (ι → ℤ))
    (sample : ∀ θ ∈ Crystal.unitCell, ∀ n, n ∈ A θ ↔ Crystal.latticeCast n + θ ∈ S)
    (p : (ι → ℤ) → ℂ) (sym : ∀ h, p (-h) = star (p h))
    (sqSummable : Summable (weight p))
    (zeroBulk : (∑' h, weight p h) = (p 0).re) :
    (∫⁻ θ in Crystal.unitCell, ENNReal.ofReal (varianceTrace p (A θ))).toReal =
      ∑' h, weight p h * volumeLoss S h := by
  have hv : ∀ h, volume (S \ (fun x => Crystal.latticeCast h + x) ⁻¹' S) ≤ volume S :=
    fun _ => measure_mono sdiff_subset
  have nonneg := fun h => mul_nonneg (Complex.normSq_nonneg (p h)) (volumeLoss_nonneg S h)
  have summableLoss : Summable fun h => weight p h * volumeLoss S h := by
    apply (sqSummable.mul_right (volume S).toReal).of_norm_bounded
    intro h
    unfold weight
    rw [Real.norm_eq_abs, abs_of_nonneg (nonneg h)]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono finiteVolume.ne (hv h))
      (Complex.normSq_nonneg _)
  have eq := Crystal.averaged_varianceTrace_sub_bulk S hS A sample p sym sqSummable
  change (∫⁻ θ in Crystal.unitCell, ENNReal.ofReal (varianceTrace p (A θ) -
        ((A θ).card : ℝ) * ((p 0).re - ∑' h, weight p h))) = _ at eq
  rw [zeroBulk, sub_self] at eq
  simp only [mul_zero, sub_zero] at eq
  rw [eq]
  have term : ∀ h, ENNReal.ofReal (Complex.normSq (p h)) *
      volume (S \ (fun x => Crystal.latticeCast h + x) ⁻¹' S) =
    ENNReal.ofReal (weight p h * volumeLoss S h) := by
    intro h
    unfold weight
    rw [ENNReal.ofReal_mul (Complex.normSq_nonneg _)]
    rw [volumeLoss, ENNReal.ofReal_toReal ((hv h).trans_lt finiteVolume).ne]
  simp_rw [term]
  rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun h => weight p h * volumeLoss S h)
    nonneg summableLoss]
  exact ENNReal.toReal_ofReal (tsum_nonneg nonneg)

/-- A common area normalization can be applied to both the finite trace
and its geometric shift mean. -/
theorem trace_sub_mean_eq_defect (S : Set (ι → ℝ)) (hS : MeasurableSet S)
    (finiteVolume : volume S < ⊤) (A : (ι → ℝ) → Finset (ι → ℤ))
    (sample : ∀ θ ∈ Crystal.unitCell, ∀ n, n ∈ A θ ↔ Crystal.latticeCast n + θ ∈ S)
    (p : (ι → ℤ) → ℂ) (sym : ∀ h, p (-h) = star (p h))
    (sqSummable : Summable (weight p))
    (zeroBulk : (∑' h, weight p h) = (p 0).re)
    (rescale : ℝ) (θ : ι → ℝ) :
    rescale * (varianceTrace p (A θ) -
      (∫⁻ u in Crystal.unitCell, ENNReal.ofReal (varianceTrace p (A u))).toReal) =
    ∑' h, weight p h * (rescale * ((Crystal.crossings (A θ) h : ℝ) - volumeLoss S h)) := by
  have nonneg := fun h => Complex.normSq_nonneg (p h)
  have hLoss : Summable fun h => weight p h * volumeLoss S h := by
    apply (sqSummable.mul_right (volume S).toReal).of_norm_bounded
    intro h
    unfold weight
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (nonneg h) (volumeLoss_nonneg S h))]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono finiteVolume.ne (measure_mono sdiff_subset))
      (nonneg h)
  have hCross : Summable fun h => weight p h * (Crystal.crossings (A θ) h : ℝ) := by
    apply (sqSummable.mul_right ((A θ).card : ℝ)).of_norm_bounded
    intro h
    unfold weight
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (nonneg h) (Nat.cast_nonneg _))]
    have hc : Crystal.crossings (A θ) h ≤ (A θ).card := Finset.card_filter_le _ _
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (nonneg h)
  rw [shiftMean_eq_translation_sum S hS finiteVolume A sample p sym sqSummable zeroBulk]
  unfold varianceTrace
  rw [Crystal.varianceTrace_eq_crossings p (A θ) sym sqSummable zeroBulk]
  unfold weight at hCross hLoss ⊢
  rw [← Summable.tsum_sub hCross hLoss, ← tsum_mul_left]
  congr 1
  funext h
  ring


section Sequences

variable {α : Type*} {l : Filter α}

omit [Fintype ι] in
/-- Weighted defects with moving nonnegative coefficients. Uniform
coordinate bounds ensure that a coefficient tending to zero cannot hide a
nonzero contribution to the sum. -/
private theorem movingWeight_criterion {w e : α → (ι → ℤ) → ℝ} {w₀ majorant cap : (ι → ℤ) → ℝ}
    (weightLimit : ∀ h, Tendsto (fun n => w n h) l (𝓝 (w₀ h)))
    (capBound : ∀ n h, |e n h| ≤ cap h)
    (summableMajorant : Summable majorant)
    (bounded : ∀ n h, |w n h * e n h| ≤ majorant h)
    (negative : ∀ h, Tendsto (fun n => max (-(w n h * e n h)) 0) l (𝓝 0)) :
    Tendsto (fun n => ∑' h, w n h * e n h) l (𝓝 0) ↔
      ∀ h, w₀ h ≠ 0 → Tendsto (fun n => e n h) l (𝓝 0) := by
  rw [Crystal.defect_tendsto_zero_iff summableMajorant bounded negative]
  constructor
  · intro limits h h₀
    have quotient := (limits h).div (weightLimit h) h₀
    rw [zero_div] at quotient
    apply quotient.congr'
    have nonzero := (weightLimit h).eventually_ne h₀
    filter_upwards [nonzero] with n hn
    exact mul_div_cancel_left₀ (e n h) hn
  · intro limits h
    by_cases h₀ : w₀ h = 0
    · have absLimit : Tendsto (fun n => |w n h| * cap h) l (𝓝 0) := by
        simpa [h₀, Real.norm_eq_abs] using (weightLimit h).norm.mul_const (cap h)
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp only [Real.norm_eq_abs]
      exact squeeze_zero (fun _ => abs_nonneg _) (fun n => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (capBound n h) (abs_nonneg _)) absLimit
    · simpa using (weightLimit h).mul (limits h h₀)

/-- The expected variance uses the half-open unit-cell probability measure. -/
def shiftMean (p : (ι → ℤ) → ℂ) (A : (ι → ℝ) → Finset (ι → ℤ)) : ℝ :=
  (∫⁻ u in Crystal.unitCell, ENNReal.ofReal (varianceTrace p (A u))).toReal

/-- Subtract the exact continuum translation deficit before normalizing the
finite count by the chosen area scale. -/
def crossingDefect (S : Set (ι → ℝ)) (A : Finset (ι → ℤ))
    (rescale : ℝ) (h : ι → ℤ) : ℝ :=
  rescale * ((Crystal.crossings A h : ℝ) - volumeLoss S h)

/-- A variance criterion for arbitrary sequences of regions, normalizations,
shifts and zero-temperature symbols. The normalized variance approaches its
shift mean precisely when each normalized crossing discrepancy approaches
zero on the nonzero support of the limiting squared kernel. -/
theorem variance_tendsto_shiftMean_iff
    (S : α → Set (ι → ℝ)) (hS : ∀ n, MeasurableSet (S n))
    (finiteVolume : ∀ n, volume (S n) < ⊤)
    (A : α → (ι → ℝ) → Finset (ι → ℤ))
    (sample : ∀ n θ, θ ∈ Crystal.unitCell →
      ∀ h, h ∈ A n θ ↔ Crystal.latticeCast h + θ ∈ S n)
    (p : α → (ι → ℤ) → ℂ) (sym : ∀ n h, p n (-h) = star (p n h))
    (sqSummable : ∀ n, Summable (weight (p n)))
    (zeroBulk : ∀ n, (∑' h, weight (p n) h) = (p n 0).re)
    (rescale : α → ℝ) (θ : α → ι → ℝ)
    (w₀ cap majorant : (ι → ℤ) → ℝ)
    (weightLimit : ∀ h, Tendsto (fun n => weight (p n) h) l (𝓝 (w₀ h)))
    (capBound : ∀ n h, |crossingDefect (S n) (A n (θ n)) (rescale n) h| ≤ cap h)
    (summableMajorant : Summable majorant)
    (dominated : ∀ n h, |weight (p n) h *
      crossingDefect (S n) (A n (θ n)) (rescale n) h| ≤ majorant h)
    (negative : ∀ h, Tendsto (fun n =>
      max (-(weight (p n) h * crossingDefect (S n) (A n (θ n)) (rescale n) h)) 0) l (𝓝 0)) :
    Tendsto (fun n => rescale n *
      (varianceTrace (p n) (A n (θ n)) - shiftMean (p n) (A n))) l (𝓝 0) ↔
      ∀ h, w₀ h ≠ 0 → Tendsto (fun n =>
        crossingDefect (S n) (A n (θ n)) (rescale n) h) l (𝓝 0) := by
  have eq : ∀ n, rescale n *
      (varianceTrace (p n) (A n (θ n)) - shiftMean (p n) (A n)) =
      ∑' h, weight (p n) h * crossingDefect (S n) (A n (θ n)) (rescale n) h := by
    intro n
    exact trace_sub_mean_eq_defect (S n) (hS n) (finiteVolume n) (A n) (sample n)
      (p n) (sym n) (sqSummable n) (zeroBulk n) (rescale n) (θ n)
  simp_rw [eq]
  exact movingWeight_criterion weightLimit capBound summableMajorant dominated negative

/-- A limit for the rescaled continuum loss identifies the crossing-defect
test with convergence to that projected translation count. -/
theorem crossingDefect_tendsto_zero_iff
    (S : α → Set (ι → ℝ)) (A : α → Finset (ι → ℤ)) (rescale : α → ℝ)
    (h : ι → ℤ) (projected : ℝ)
    (continuumLimit : Tendsto (fun n => rescale n * volumeLoss (S n) h) l (𝓝 projected)) :
    Tendsto (fun n => crossingDefect (S n) (A n) (rescale n) h) l (𝓝 0) ↔
    Tendsto (fun n => rescale n * (Crystal.crossings (A n) h : ℝ)) l (𝓝 projected) := by
  constructor
  · intro hd
    have sum := hd.add continuumLimit
    simp only [zero_add, crossingDefect, mul_sub, sub_add_cancel] at sum
    exact sum
  · intro hc
    have difference := hc.sub continuumLimit
    simpa only [crossingDefect, mul_sub, sub_self] using difference


/-- If the normalized continuum volume losses converge to their projected
translation areas, and the normalized shift mean approaches the chosen
geometric term, then convergence to that term is equivalent to convergence
of the individual normalized crossing counts on the limiting Fourier
support. These two geometric limits are hypotheses. -/
theorem variance_tendsto_geometric_iff
    (S : α → Set (ι → ℝ)) (hS : ∀ n, MeasurableSet (S n))
    (finiteVolume : ∀ n, volume (S n) < ⊤)
    (A : α → (ι → ℝ) → Finset (ι → ℤ))
    (sample : ∀ n θ, θ ∈ Crystal.unitCell →
      ∀ h, h ∈ A n θ ↔ Crystal.latticeCast h + θ ∈ S n)
    (p : α → (ι → ℤ) → ℂ) (sym : ∀ n h, p n (-h) = star (p n h))
    (sqSummable : ∀ n, Summable (weight (p n)))
    (zeroBulk : ∀ n, (∑' h, weight (p n) h) = (p n 0).re)
    (rescale : α → ℝ) (θ : α → ι → ℝ)
    (w₀ cap majorant : (ι → ℤ) → ℝ)
    (weightLimit : ∀ h, Tendsto (fun n => weight (p n) h) l (𝓝 (w₀ h)))
    (capBound : ∀ n h, |crossingDefect (S n) (A n (θ n)) (rescale n) h| ≤ cap h)
    (summableMajorant : Summable majorant)
    (dominated : ∀ n h, |weight (p n) h *
      crossingDefect (S n) (A n (θ n)) (rescale n) h| ≤ majorant h)
    (negative : ∀ h, Tendsto (fun n =>
      max (-(weight (p n) h * crossingDefect (S n) (A n (θ n)) (rescale n) h)) 0) l (𝓝 0))
    (geometric : α → ℝ) (projected : (ι → ℤ) → ℝ)
    (meanLimit : Tendsto (fun n => rescale n * shiftMean (p n) (A n) - geometric n) l (𝓝 0))
    (continuumLimit : ∀ h, w₀ h ≠ 0 →
      Tendsto (fun n => rescale n * volumeLoss (S n) h) l (𝓝 (projected h))) :
    Tendsto (fun n => rescale n * varianceTrace (p n) (A n (θ n)) - geometric n) l (𝓝 0) ↔
      ∀ h, w₀ h ≠ 0 → Tendsto (fun n =>
        rescale n * (Crystal.crossings (A n (θ n)) h : ℝ)) l (𝓝 (projected h)) := by
  have bridge := variance_tendsto_shiftMean_iff S hS finiteVolume A sample p sym sqSummable
    zeroBulk rescale θ w₀ cap majorant weightLimit capBound summableMajorant dominated negative
  constructor
  · intro hLimit h h₀
    have varianceLimit := hLimit.sub meanLimit
    simp only [sub_sub_sub_cancel_right, ← mul_sub, sub_self] at varianceLimit
    exact (crossingDefect_tendsto_zero_iff S (fun n => A n (θ n)) rescale h (projected h)
      (continuumLimit h h₀)).mp ((bridge.mp varianceLimit) h h₀)
  · intro countLimit
    have varianceLimit := bridge.mpr (fun h h₀ =>
      (crossingDefect_tendsto_zero_iff S (fun n => A n (θ n)) rescale h (projected h)
        (continuumLimit h h₀)).mpr (countLimit h h₀))
    have result := varianceLimit.add meanLimit
    simpa only [mul_sub, sub_add_sub_cancel, add_zero] using result


end Sequences

#print axioms shiftMean_eq_translation_sum
#print axioms trace_sub_mean_eq_defect
#print axioms variance_tendsto_shiftMean_iff
#print axioms crossingDefect_tendsto_zero_iff
#print axioms variance_tendsto_geometric_iff

end Lattice.Sampling
