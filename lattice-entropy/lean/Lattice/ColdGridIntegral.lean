module

public import Lattice.ColdGridCells

@[expose] public section

noncomputable section
open scoped Classical Pointwise BigOperators
open Set MeasureTheory Lattice.Crystal

namespace Lattice.ColdGrid

variable {d : Type*} [Fintype d] {N : ℕ}

/-- The affine map defining a subcell is a measurable equivalence of the
ambient vector space when the refinement factor is positive. -/
def offsetEquiv (hN : 0 < N) (r : d → Fin N) : (d → ℝ) ≃ᵐ (d → ℝ) :=
  (MeasurableEquiv.addLeft (latticeCast (res r))).trans
    ((Homeomorph.smul (Units.mk0 (N : ℝ)⁻¹ (by positivity))).toMeasurableEquiv)

@[simp] theorem offsetEquiv_apply (hN : 0 < N) (r : d → Fin N) (x : d → ℝ) :
    offsetEquiv hN r x = offset r x := rfl

theorem map_offset_volume (hN : 0 < N) (r : d → Fin N) :
    Measure.map (offset r) volume = ENNReal.ofReal ((N : ℝ) ^ Fintype.card d) • volume := by
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  change Measure.map ((fun x : d → ℝ ↦ (N : ℝ)⁻¹ • x) ∘ (fun x ↦ latticeCast (res r) + x)) volume = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), (measurePreserving_add_left volume (latticeCast (res r))).map_eq]
  rw [Measure.map_addHaar_smul volume (inv_ne_zero hp.ne'), Module.finrank_pi, inv_pow, inv_inv,
    abs_of_nonneg (pow_nonneg hp.le _)]

/-- Exact Jacobian on each half-open subcell, including the restriction of
the sampling measure. -/
theorem map_offset_unitCell (hN : 0 < N) (r : d → Fin N) :
    Measure.map (offset r) (volume.restrict unitCell) =
      ENNReal.ofReal ((N : ℝ) ^ Fintype.card d) • volume.restrict (cell r) := by
  let e := offsetEquiv hN r
  have hpre : offset r ⁻¹' cell r = unitCell :=
    Set.preimage_image_eq _ (show Function.Injective (offset r) from e.injective)
  have hm : MeasurableEmbedding (offset r) := e.measurableEmbedding
  rw [← hpre, ← hm.restrict_map, map_offset_volume hN, Measure.restrict_smul]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
/-- A function integrable on the unit cube remains integrable when sampled
at any one of the refinement shifts. -/
theorem integrable_offset (hN : 0 < N) (r : d → Fin N) {f : (d → ℝ) → F}
    (hf : IntegrableOn f unitCell volume) : IntegrableOn (fun θ ↦ f (offset r θ)) unitCell volume := by
  let e := offsetEquiv hN r
  have he := (hf.mono_set (cell_subset hN r)).smul_measure
    (c := ENNReal.ofReal ((N : ℝ) ^ Fintype.card d)) ENNReal.ofReal_ne_top
  have hm := (integrable_map_equiv (μ := volume.restrict unitCell) e f)
  change Integrable f (Measure.map (offset r) (volume.restrict unitCell)) ↔
    IntegrableOn (fun θ ↦ f (offset r θ)) unitCell volume at hm
  rw [map_offset_unitCell hN r] at hm
  exact hm.mp he

/-- Change of variables for one subcell, valid also for vector-valued
Bochner integrals. -/
theorem integral_cell (hN : 0 < N) (r : d → Fin N) (f : (d → ℝ) → F) :
    (∫ x in cell r, f x) = ((N : ℝ) ^ Fintype.card d)⁻¹ • ∫ θ in unitCell, f (offset r θ) := by
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  have h := integral_map_equiv (μ := volume.restrict unitCell) (offsetEquiv hN r) f
  change (∫ x, f x ∂Measure.map (offset r) (volume.restrict unitCell)) = ∫ θ in unitCell, f (offset r θ) at h
  rw [map_offset_unitCell hN r, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hp.le _)] at h
  rw [← h, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hp.ne'), one_smul]

/-- The exact finite-grid disintegration of integration over the unit
cube. Each residue class contributes an identical Jacobian factor. -/
theorem integral_disintegration (hN : 0 < N) {f : (d → ℝ) → F}
    (hf : IntegrableOn f unitCell volume) :
    (∫ x in unitCell, f x) = ((N : ℝ) ^ Fintype.card d)⁻¹ •
      ∑ r : d → Fin N, ∫ θ in unitCell, f (offset r θ) := by
  conv_lhs => rw [← iUnion_cell (d := d) hN]
  rw [integral_iUnion_fintype (cell_measurable hN) (cell_disjoint hN)
    (fun r ↦ hf.mono_set (cell_subset hN r))]
  simp_rw [integral_cell hN]
  rw [Finset.smul_sum]

theorem integral_disintegration_real (hN : 0 < N) {f : (d → ℝ) → ℝ}
    (hf : IntegrableOn f unitCell volume) :
    (∫ x in unitCell, f x) =
      (∑ r : d → Fin N, ∫ θ in unitCell, f (offset r θ)) / (N : ℝ) ^ Fintype.card d := by
  simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using integral_disintegration hN hf

end Lattice.ColdGrid
