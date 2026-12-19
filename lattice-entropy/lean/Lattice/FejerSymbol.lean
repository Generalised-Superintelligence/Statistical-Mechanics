module

public import Lattice.Symbol
public import Mathlib.Data.Int.Interval

/-!
# Positive finite Fourier averaging

A normalized squared Fourier sum is a positive averaging kernel. Its
Fourier coefficients are the normalized difference counts of the finite
set of frequencies. Taking its convolution with an occupation therefore
preserves the occupation bounds.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology UnitAddTorus
open scoped Classical ComplexConjugate InnerProductSpace Lattice.Symbol
open Lattice.Symbol

namespace Lattice.FejerSymbol

variable {d : Type*} [Fintype d]

/-- The number of ordered pairs of frequencies with the stated difference. -/
def multiplicity (B : Finset (d → ℤ)) (h : d → ℤ) : ℕ :=
  ((B.product B).filter (fun ij => ij.1 - ij.2 = h)).card

def raw (B : Finset (d → ℤ)) (t y : UnitAddTorus d) : ℝ :=
  ‖∑ i ∈ B, mFourier i t * conj (mFourier i y)‖ ^ 2

def polynomial (B : Finset (d → ℤ)) (a : UnitAddTorus d → ℝ) (t : UnitAddTorus d) : ℂ :=
  (B.card : ℂ)⁻¹ * ∑ ij ∈ B.product B,
    mFourier (ij.1 - ij.2) t * coeff a (ij.1 - ij.2)

def average (B : Finset (d → ℤ)) (a : UnitAddTorus d → ℝ) (t : UnitAddTorus d) : ℝ :=
  (polynomial B a t).re

private lemma character_bound (h : d → ℤ) (t : UnitAddTorus d) :
    ‖mFourier h t‖ ≤ 1 := by
  exact ((mFourier h).norm_coe_le_norm t).trans_eq mFourier_norm

lemma orthogonal (i j : d → ℤ) :
    (∫ t : UnitAddTorus d, mFourier (-i) t * mFourier j t) =
      if i = j then 1 else 0 := by
  have e := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := d))) i j
  rw [ContinuousMap.inner_toLp] at e
  simpa only [mFourier_neg, mul_comm] using e

private lemma split_character (i j : d → ℤ) (t : UnitAddTorus d) :
    mFourier (i-j) t = mFourier i t * conj (mFourier j t) := by
  rw [sub_eq_add_neg, mFourier_add, mFourier_neg]

private lemma raw_expansion (B : Finset (d → ℤ)) (t y : UnitAddTorus d) :
    (raw B t y : ℂ) = ∑ ij ∈ B.product B,
      mFourier (ij.1 - ij.2) t * mFourier (-(ij.1 - ij.2)) y := by
  unfold raw
  rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul, Finset.product_eq_sprod,
    Finset.sum_product B B (fun ij => mFourier (ij.1-ij.2) t * mFourier (-(ij.1-ij.2)) y)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [map_mul, starRingEnd_self_apply, mFourier_neg, split_character]
  ring

private lemma character_integrable {a : UnitAddTorus d → ℝ} (ha : Occupation a)
    (h : d → ℤ) :
    Integrable (fun t => mFourier h t * (a t : ℂ)) := by
  exact (ha.lp.integrable (by norm_num)).bdd_mul
    ((mFourier h).continuous.measurable.aestronglyMeasurable)
    (ae_of_all _ (character_bound h))

private lemma integral_raw_mul {a : UnitAddTorus d → ℝ} (ha : Occupation a)
    (B : Finset (d → ℤ)) (t : UnitAddTorus d) :
    ((∫ y, a y * raw B t y : ℝ):ℂ) =
      ∑ ij ∈ B.product B, mFourier (ij.1 - ij.2) t * coeff a (ij.1 - ij.2) := by
  rw [← integral_complex_ofReal]
  simp_rw [Complex.ofReal_mul, raw_expansion, Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun ij hij => ?_
    have e : (fun y => (a y : ℂ) * (mFourier (ij.1-ij.2) t *
        mFourier (-(ij.1-ij.2)) y)) =
      (fun y => mFourier (ij.1-ij.2) t *
        (mFourier (-(ij.1-ij.2)) y * (a y : ℂ))) := by
      funext y; ring
    rw [e, integral_const_mul]
    rfl
  · intro ij hij
    exact ((character_integrable ha (-(ij.1-ij.2))).const_mul
      (mFourier (ij.1-ij.2) t)).congr (ae_of_all _ fun y => by ring)

lemma polynomial_real {a : UnitAddTorus d → ℝ} (ha : Occupation a)
    (B : Finset (d → ℤ)) (t : UnitAddTorus d) :
    polynomial B a t = ↑((∫ y, a y * raw B t y) / (B.card : ℝ)) := by
  rw [polynomial, ← integral_raw_mul ha, Complex.ofReal_div, Complex.ofReal_natCast]
  ring

lemma average_integral {a : UnitAddTorus d → ℝ} (ha : Occupation a)
    (B : Finset (d → ℤ)) (t : UnitAddTorus d) :
    average B a t = (∫ y, a y * raw B t y) / (B.card : ℝ) := by
  rw [average, polynomial_real ha, Complex.ofReal_re]

lemma average_coe {a : UnitAddTorus d → ℝ} (ha : Occupation a)
    (B : Finset (d → ℤ)) (t : UnitAddTorus d) :
    (average B a t : ℂ) = polynomial B a t := by
  rw [average_integral ha, polynomial_real ha]

omit [Fintype d] in
private lemma constant_occupation : Occupation (fun _ : UnitAddTorus d => 1) :=
  ⟨measurable_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩

private lemma constant_coeff (h : d → ℤ) :
    coeff (fun _ : UnitAddTorus d => 1) h = if h = 0 then 1 else 0 := by
  have e := orthogonal h (0 : d → ℤ)
  simpa [coeff, mFourierCoeff, smul_eq_mul, mFourier_zero] using e

lemma raw_mass (B : Finset (d → ℤ)) (t : UnitAddTorus d) :
    (∫ y, raw B t y) = (B.card : ℝ) := by
  apply Complex.ofReal_injective
  have h := integral_raw_mul constant_occupation B t
  simp only [one_mul] at h
  rw [h, Finset.product_eq_sprod, Finset.sum_product B B (fun ij =>
    mFourier (ij.1-ij.2) t * coeff (fun _ : UnitAddTorus d => 1) (ij.1-ij.2))]
  have e (i j : d → ℤ) :
      mFourier (i-j) t * coeff (fun _ : UnitAddTorus d => 1) (i-j) =
        if i = j then (1 : ℂ) else 0 := by
    by_cases hp : i = j
    · subst j
      simp [constant_coeff, mFourier_zero]
    · simp [constant_coeff, hp, sub_eq_zero]
  simp_rw [e]
  simp

private lemma raw_integrable (B : Finset (d → ℤ)) (t : UnitAddTorus d) :
    Integrable (raw B t) := by
  have hc : Continuous (raw B t) := by
    unfold raw
    fun_prop
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem occupation {a : UnitAddTorus d → ℝ} (ha : Occupation a)
    {B : Finset (d → ℤ)} (hB : B.Nonempty) : Occupation (average B a) := by
  refine ⟨?_, fun t => ?_⟩
  · have hc : Continuous (average B a) := by
      unfold average polynomial
      fun_prop
    exact hc.measurable
  have hi : Integrable (fun y => a y * raw B t y) := by
    exact (raw_integrable B t).bdd_mul ha.meas.aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (ha.bounds y).1]
        exact (ha.bounds y).2)
  have hb : 0 < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hB
  rw [average_integral ha]
  constructor
  · exact div_nonneg (integral_nonneg fun y => mul_nonneg (ha.bounds y).1 (sq_nonneg _)) hb.le
  · apply (div_le_one hb).2
    rw [← raw_mass B t]
    exact integral_mono hi (raw_integrable B t)
      (fun y => mul_le_of_le_one_left (sq_nonneg _) (ha.bounds y).2)

private lemma weighted_character_integrable
    (a : UnitAddTorus d → ℝ) (h : d → ℤ) (ij : (d → ℤ) × (d → ℤ)) :
    Integrable (fun t => mFourier (-h) t *
      (mFourier (ij.1-ij.2) t * coeff a (ij.1-ij.2))) := by
  have hc : Continuous (fun t => mFourier (-h) t *
      (mFourier (ij.1-ij.2) t * coeff a (ij.1-ij.2))) := by fun_prop
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem coefficient {a : UnitAddTorus d → ℝ} (ha : Occupation a)
    (B : Finset (d → ℤ)) (h : d → ℤ) :
    coeff (average B a) h =
      ((multiplicity B h : ℂ) / (B.card : ℂ)) * coeff a h := by
  unfold coeff mFourierCoeff
  simp_rw [average_coe ha, polynomial, smul_eq_mul]
  have e (t : UnitAddTorus d) :
      mFourier (-h) t * ((B.card:ℂ)⁻¹ * ∑ ij ∈ B.product B,
        mFourier (ij.1-ij.2) t * coeff a (ij.1-ij.2)) =
      (B.card:ℂ)⁻¹ * ∑ ij ∈ B.product B,
        mFourier (-h) t * (mFourier (ij.1-ij.2) t * coeff a (ij.1-ij.2)) := by
    rw [← mul_assoc, mul_comm (mFourier (-h) t), mul_assoc, Finset.mul_sum]
  simp_rw [e]
  rw [integral_const_mul, integral_finsetSum _ (fun ij hij =>
    weighted_character_integrable a h ij)]
  have e2 (ij : (d → ℤ) × (d → ℤ)) :
      (∫ t : UnitAddTorus d, mFourier (-h) t *
          (mFourier (ij.1-ij.2) t * coeff a (ij.1-ij.2))) =
        if ij.1-ij.2 = h then coeff a h else 0 := by
    simp_rw [← mul_assoc, integral_mul_const, orthogonal]
    by_cases hp : ij.1-ij.2 = h
    · rw [ite_eq_left hp.symm, ite_eq_left hp, hp, one_mul]
    · rw [ite_eq_right (Ne.symm hp), ite_eq_right hp, zero_mul]
  simp_rw [e2]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (B.card:ℂ)⁻¹ * ((multiplicity B h : ℂ) * coeff a h) =
    ((multiplicity B h : ℂ) / (B.card : ℂ)) * coeff a h
  ring

end Lattice.FejerSymbol
