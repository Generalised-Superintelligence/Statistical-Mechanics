module

public import Lattice.PatternSectionCore

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Metric Real
open scoped Classical Pointwise
open Lattice.Crystal Lattice.Sampling Lattice.Atoms Lattice.Rescale Lattice.ConvexSample
open Lattice.TubeCounting (point cellDiameter)
open Continuum.GraphTube (tube Thin)
namespace Lattice.PatternSection

variable {d : Type*} [Fintype d]

def physicalTube (D : Set (d → ℝ)) (R B L : ℝ) : Set (d → ℝ) :=
  L • ((WithLp.toLp 2 : (d → ℝ) → EuclideanSpace ℝ d) ⁻¹' tube (region D) R (B/L))

theorem physicalTube_measurable (D : Set (d → ℝ)) (R B : ℝ) {L : ℝ} (hL : 0 < L) :
    MeasurableSet (physicalTube D R B L) := by
  have e : physicalTube D R B L =
      (fun x : d → ℝ => L⁻¹ • x) ⁻¹'
        ((WithLp.toLp 2 : (d → ℝ) → EuclideanSpace ℝ d) ⁻¹' tube (region D) R (B/L)) := by
    ext x
    unfold physicalTube
    rw [mem_smul_set_iff_inv_smul_mem₀ hL.ne']
    rfl
  rw [e]
  exact (((Continuum.GraphTube.compact _ _ _).measurableSet).preimage
    (PiLp.continuous_toLp 2 (fun _ : d => ℝ)).measurable).preimage (by fun_prop)

theorem physicalTube_volume (D : Set (d → ℝ)) (R B : ℝ) {L : ℝ} (hL : 0 < L) :
    volume (physicalTube D R B L) =
      ENNReal.ofReal (L ^ Fintype.card d) * volume (tube (region D) R (B/L)) := by
  unfold physicalTube
  rw [Measure.addHaar_smul_of_nonneg volume hL.le, Module.finrank_pi]
  congr 1
  exact (PiLp.volume_preserving_toLp d).measure_preimage
    (Continuum.GraphTube.compact _ _ _).measurableSet.nullMeasurableSet

theorem physicalTube_finite (D : Set (d → ℝ)) (R B : ℝ) {L : ℝ} (hL : 0 < L) :
    volume (physicalTube D R B L) < ⊤ := by
  rw [physicalTube_volume D R B hL]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Continuum.GraphTube.finite _ _ _).lt_top

theorem physicalTube_bound (D : Set (d → ℝ)) {R K B L : ℝ}
    (thin : Thin (region D) R K) (hB : 0 < B) (hL : 1 ≤ L) :
    areaInv d L * (volume (physicalTube D R B L)).toReal ≤ K*B := by
  have pos := zero_lt_one.trans_le hL
  have h := thin.2 (B/L) (div_pos hB pos)
  rw [physicalTube_volume D R B pos,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  have e : areaInv d L*(L^Fintype.card d*
      (volume (tube (region D) R (B/L))).toReal) =
      L*(volume (tube (region D) R (B/L))).toReal := by
    unfold areaInv
    field_simp
  rw [e]
  refine (mul_le_mul_of_nonneg_left h pos.le).trans_eq ?_
  field_simp

/-- A set of sites all within B/L of the frontier in the original
coordinates has bounded normalized cardinality. The entire unit shift
cell can be charged to an only slightly larger boundary tube. -/
theorem cardinal_near_frontier (D : Set (d → ℝ)) (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (region D)) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ θ ∈ unitCell, ∀ T : Finset (d → ℤ),
      (∀ n ∈ T, ∃ z ∈ frontier (region D), dist (point L n θ) z ≤ B/L) →
      areaInv d L * (T.card : ℝ) ≤ C := by
  obtain ⟨R,hR⟩ := ((Atoms.bounded bnd).closure).exists_norm_le
  let W := B+cellDiameter d
  have hW : 0 < W := add_pos_of_nonneg_of_pos hB TubeCounting.cellDiameter_pos
  obtain ⟨K,hK⟩ := Continuum.GraphTube.thin (Atoms.bounded bnd) smooth (R+W)
  refine ⟨K*W,mul_nonneg hK.1 hW.le,fun L hL θ hθ T hT => ?_⟩
  have pos := zero_lt_one.trans_le hL
  have cover (n : d → ℤ) (hn : n ∈ T) (ψ : d → ℝ) (hψ : ψ ∈ unitCell) :
      latticeCast n+ψ ∈ physicalTube D (R+W) W L := by
    obtain ⟨z,hz,hd⟩ := hT n hn
    have hdist := TubeCounting.point_dist pos n ψ θ hψ hθ
    have ht : dist (point L n ψ) z ≤ W/L :=
      (dist_triangle _ _ _).trans ((add_le_add hdist hd).trans_eq (by unfold W; ring))
    have hzR : ‖z‖ ≤ R := hR z (frontier_subset_closure hz)
    have hnorm : ‖point L n ψ‖ ≤ R+W := by
      have e := dist_triangle (point L n ψ) z (0:EuclideanSpace ℝ d)
      simp only [dist_zero_right] at e
      linarith [ht,hzR,div_le_self hW.le hL]
    unfold physicalTube
    rw [mem_smul_set_iff_inv_smul_mem₀ pos.ne']
    exact ⟨hnorm,z,hz,ht⟩
  have count := TubeCounting.card_le_volume (physicalTube D (R+W) W L)
    (physicalTube_measurable D _ _ pos) (physicalTube_finite D _ _ pos) T cover
  exact (mul_le_mul_of_nonneg_left count (by unfold areaInv; positivity)).trans
    (physicalTube_bound D hK hW hL)

end Lattice.PatternSection
