module

public import Lattice.ColdGridIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

noncomputable section
open scoped Classical ENNReal Pointwise BigOperators
open Set MeasureTheory

namespace Lattice.BadGrid

def badSites (F : Set ℝ) (M : ℕ) (θ : ℝ) : Finset ℕ :=
  (Finset.range M).filter fun n ↦ ((n : ℝ) + θ) / (M : ℝ) ∈ F

def slice (E : Set ℝ) (n : ℕ) : Set ℝ := E ∩ Set.Ioo (n : ℝ) ((n : ℝ) + 1)

theorem slice_disjoint (E : Set ℝ) : Pairwise (Function.onFun Disjoint (slice E)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  obtain ⟨_,hi₀,hi₁⟩ := hi
  obtain ⟨_,hj₀,hj₁⟩ := hj
  rcases lt_or_gt_of_ne hij with h | h
  · have he : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    linarith
  · have he : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    linarith

theorem slice_integral (E : Set ℝ) (hE : MeasurableSet E) (n : ℕ) :
    (∫⁻ θ in Ioo (0 : ℝ) 1, if (n : ℝ) + θ ∈ E then (1 : ℝ≥0∞) else 0) = volume (slice E n) := by
  let B := (fun x : ℝ ↦ (n : ℝ) + x) ⁻¹' E
  have hB : MeasurableSet B := hE.preimage (by fun_prop)
  change (∫⁻ θ in Ioo (0 : ℝ) 1, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) θ) = _
  rw [lintegral_indicator_const hB, one_mul, Measure.restrict_apply hB]
  have he : B ∩ Ioo (0 : ℝ) 1 = (fun x : ℝ ↦ (n : ℝ) + x) ⁻¹' slice E n := by
    ext x
    change ((n : ℝ) + x ∈ E ∧ 0 < x ∧ x < 1) ↔
      ((n : ℝ) + x ∈ E ∧ (n : ℝ) < (n : ℝ) + x ∧ (n : ℝ) + x < (n : ℝ) + 1)
    simp
  rw [he]
  exact (measurePreserving_add_left volume (n : ℝ)).measure_preimage (hE.inter measurableSet_Ioo).nullMeasurableSet

/-- The expected number of forbidden centres on a shifted M-grid is at
most M times the measure of the forbidden set. -/
theorem average_bad_bound (F : Set ℝ) (hF : MeasurableSet F) {M : ℕ} (hM : 0 < M) :
    (∫⁻ θ in Ioo (0 : ℝ) 1, ((badSites F M θ).card : ℝ≥0∞)) ≤ (M : ℝ≥0∞) * volume F := by
  have hp : 0 < (M : ℝ) := by exact_mod_cast hM
  let E := (M : ℝ) • F
  have hE : MeasurableSet E := by
    have heq : E = (fun x : ℝ ↦ (M : ℝ)⁻¹ • x) ⁻¹' F := by
      ext x
      exact Set.mem_smul_set_iff_inv_smul_mem₀ hp.ne' F x
    rw [heq]
    exact hF.preimage (by fun_prop)
  have he (n : ℕ) (θ : ℝ) : ((n : ℝ) + θ) / (M : ℝ) ∈ F ↔ (n : ℝ) + θ ∈ E := by
    change _ ↔ (n : ℝ) + θ ∈ (M : ℝ) • F
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hp.ne', smul_eq_mul, div_eq_mul_inv, mul_comm ((n : ℝ) + θ)]
  have hcount (θ : ℝ) : ((badSites F M θ).card : ℝ≥0∞) =
      ∑ n ∈ Finset.range M, if (n : ℝ) + θ ∈ E then (1 : ℝ≥0∞) else 0 := by
    unfold badSites
    simp_rw [he]
    rw [← Finset.sum_filter]
    simp
  simp_rw [hcount]
  rw [lintegral_finsetSum (Finset.range M) (fun n _ ↦ ?_)]
  · simp_rw [slice_integral E hE]
    rw [← measure_biUnion_finset (fun i _ j _ h ↦ slice_disjoint E h) (fun n _ ↦ hE.inter measurableSet_Ioo)]
    have hsub : (⋃ n ∈ Finset.range M, slice E n) ⊆ E := by
      intro x hx
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
      obtain ⟨_,hxn⟩ := Set.mem_iUnion.mp hn
      exact hxn.1
    refine (measure_mono hsub).trans_eq ?_
    change volume ((M : ℝ) • F) = _
    rw [Measure.addHaar_smul volume, Module.finrank_self, pow_one, abs_of_pos hp, ENNReal.ofReal_natCast]
  · exact Measurable.ite (hE.preimage (by fun_prop)) measurable_const measurable_const

/-- A small forbidden set admits a shift with at most half as many
forbidden centres as triples of grid sites. -/
theorem exists_small_shift (F : Set ℝ) (hF : MeasurableSet F)
    (hsmall : volume F ≤ ENNReal.ofReal (1 / 100 : ℝ)) {k : ℕ} (hk : 0 < k) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, 2 * (badSites F (3 * k) θ).card ≤ k := by
  by_contra hn
  push Not at hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hlow : ENNReal.ofReal ((k : ℝ) / 2) ≤
      ∫⁻ θ in Ioo (0 : ℝ) 1, ((badSites F (3 * k) θ).card : ℝ≥0∞) := by
    have hl := setLIntegral_mono' (μ := volume) (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
      (f := fun _ ↦ ENNReal.ofReal ((k : ℝ) / 2))
      (g := fun θ ↦ ((badSites F (3 * k) θ).card : ℝ≥0∞)) (fun θ hθ ↦ ?_)
    · rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one] at hl
      exact hl
    · have h := hn θ hθ
      have h' : (k : ℝ) < 2 * ((badSites F (3 * k) θ).card : ℝ) := by exact_mod_cast h
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  have hmul : ((3 * k : ℕ) : ℝ≥0∞) * volume F ≤
      ((3 * k : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / 100 : ℝ) := by gcongr
  have hup := (average_bad_bound F hF (M := 3 * k) (by omega)).trans hmul
  have he : ((3 * k : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / 100 : ℝ) = ENNReal.ofReal (3 * (k : ℝ) / 100) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg (3 * k))]
    push_cast
    ring_nf
  rw [he] at hup
  exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff (show 0 < (k : ℝ) / 2 by positivity)).mpr (by linarith)))
    (hlow.trans hup)

end Lattice.BadGrid
