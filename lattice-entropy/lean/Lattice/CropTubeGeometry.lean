module
public import Lattice.ActiveTube
public import Lattice.CropBox

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical Pointwise RealInnerProductSpace
open Lattice.Crystal Lattice.Atoms Lattice.Rescale
open Continuum.GraphTube (tube Thin)
namespace Lattice.CropTube

variable {d : Type*} [Fintype d]

def reach (d : Type*) [Fintype d] : ℝ := 2*ActiveTube.reach d

theorem reach_pos (d : Type*) [Fintype d] : 0 < reach d :=
  mul_pos (by norm_num) (ActiveTube.reach_pos d)

theorem shift_bound {r : ℝ} (hr : 0 < r) (u v : d → ℝ)
    (hu : ‖u‖ ≤ 5*r) (hv : ‖v‖ ≤ 5*r) :
    ‖(WithLp.toLp 2 (u-v) : EuclideanSpace ℝ d)‖ ≤ reach d*r := by
  let t := 2*r
  have ht : 0 < t := by positivity
  have hs (s : d → ℝ) (h : ‖s‖ ≤ 5*r) : ‖t⁻¹ • s‖ ≤ 3 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr ht.le), ← div_eq_inv_mul]
    apply (div_le_iff₀ ht).mpr
    dsimp [t]
    linarith
  have e : u-v = t • (t⁻¹ • u-t⁻¹ • v) := by
    rw [smul_sub,smul_smul,smul_smul,mul_inv_cancel₀ ht.ne',one_smul,one_smul]
  rw [e,WithLp.toLp_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.le]
  refine (mul_le_mul_of_nonneg_left (ActiveTube.shift_bound _ _ (hs u hu) (hs v hv)) ht.le).trans_eq ?_
  unfold reach t
  ring

theorem point_dist {L r : ℝ} (p : 0 < L) (hr : 0 < r) (m : d → ℤ)
    (u v : d → ℝ) (hu : ‖u‖ ≤ 5*r) (hv : ‖v‖ ≤ 5*r) :
    dist (TubeCounting.point L m u) (TubeCounting.point L m v) ≤ reach d*r/L := by
  rw [dist_eq_norm,TubeCounting.point,TubeCounting.point,← WithLp.toLp_sub,← smul_sub,
    add_sub_add_left_eq_sub,WithLp.toLp_smul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr p.le),div_eq_mul_inv,mul_comm (reach d*r)]
  exact mul_le_mul_of_nonneg_left (shift_bound hr u v hu hv) (inv_nonneg.mpr p.le)

def physicalTube (D : Set (d → ℝ)) (R t L : ℝ) : Set (d → ℝ) :=
  L • ((WithLp.toLp 2 : (d → ℝ) → EuclideanSpace ℝ d) ⁻¹' tube (region D) R t)

theorem tube_measurable (D : Set (d → ℝ)) (R t : ℝ) {L : ℝ} (p : 0 < L) :
    MeasurableSet (physicalTube D R t L) := by
  unfold physicalTube
  have e : L • ((WithLp.toLp 2 : (d → ℝ) → EuclideanSpace ℝ d) ⁻¹'
      tube (region D) R t) =
      (fun x : d → ℝ => L⁻¹ • x) ⁻¹' ((WithLp.toLp 2 : (d → ℝ) → EuclideanSpace ℝ d) ⁻¹'
      tube (region D) R t) := by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem₀ p.ne']
    rfl
  rw [e]
  apply MeasurableSet.preimage _ (by fun_prop)
  exact ((Continuum.GraphTube.compact _ _ _).measurableSet).preimage
    (PiLp.continuous_toLp 2 (fun _ : d => ℝ)).measurable

theorem tube_volume (D : Set (d → ℝ)) (R t : ℝ) {L : ℝ} (p : 0 < L) :
    volume (physicalTube D R t L) =
      ENNReal.ofReal (L ^ Fintype.card d) * volume (tube (region D) R t) := by
  unfold physicalTube
  rw [Measure.addHaar_smul_of_nonneg volume p.le,Module.finrank_pi]
  congr 1
  exact (PiLp.volume_preserving_toLp d).measure_preimage
    (Continuum.GraphTube.compact _ _ _).measurableSet.nullMeasurableSet

theorem tube_finite (D : Set (d → ℝ)) (R t : ℝ) {L : ℝ} (p : 0 < L) :
    volume (physicalTube D R t L) < ⊤ := by
  rw [tube_volume D R t p]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Continuum.GraphTube.finite _ _ _).lt_top

theorem cover (D : Set (d → ℝ)) (R M : ℝ)
    (radius : ∀ x ∈ region D, ‖x‖ ≤ R) {L r : ℝ}
    (p : 1 ≤ L) (hr : 1 ≤ r) (hsmall : r ≤ M*L)
    (m : d → ℤ) (u v ψ : d → ℝ) (hu : ‖u‖ ≤ 5*r) (hv : ‖v‖ ≤ 5*r)
    (hψ : ψ ∈ unitCell)
    (inside : latticeCast m+u ∈ L • D)
    (outside : latticeCast m+v ∉ L • D) :
    latticeCast m+ψ ∈ physicalTube D (R+reach d*M) (2*reach d*r/L) L := by
  have pos := zero_lt_one.trans_le p
  have rp := zero_lt_one.trans_le hr
  have hi := (TubeCounting.point_mem pos m u).mpr inside
  have ho := fun h => outside ((TubeCounting.point_mem pos m v).mp h)
  have cross := Continuum.TubeVariation.crossing hi ho (radius _ hi)
    (point_dist pos rp m v u hv hu)
  obtain ⟨_,z,hz,distz⟩ := cross
  have hψ' : ‖ψ‖ ≤ 5*r := (ActiveTube.unit_bound ψ hψ).trans (by linarith)
  have bound : reach d*r/L ≤ reach d*M := by
    apply (div_le_iff₀ pos).mpr
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsmall (reach_pos d).le
  rw [physicalTube,mem_smul_set_iff_inv_smul_mem₀ pos.ne']
  change TubeCounting.point L m ψ ∈ tube (region D) (R+reach d*M) (2*reach d*r/L)
  refine ⟨?_,z,hz,?_⟩
  · have a := dist_triangle (TubeCounting.point L m ψ) (TubeCounting.point L m u)
      (0 : EuclideanSpace ℝ d)
    simp only [dist_zero_right] at a
    linarith [point_dist pos rp m ψ u hψ' hu,radius _ hi]
  · have a := dist_triangle (TubeCounting.point L m ψ) (TubeCounting.point L m u) z
    have hb := point_dist pos rp m ψ u hψ' hu
    rw [mul_assoc,mul_div_assoc]
    linarith

theorem normalized_volume (D : Set (d → ℝ)) {R K L r : ℝ}
    (thin : Thin (region D) R K) (p : 1 ≤ L) (hr : 0 < r) :
    areaInv d L*(volume (physicalTube D R (2*reach d*r/L) L)).toReal ≤
      (2*reach d*K)*r := by
  have pos := zero_lt_one.trans_le p
  have ht := thin.2 (2*reach d*r/L) (by positivity [reach_pos d])
  rw [tube_volume D R _ pos,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  have e : areaInv d L*(L^Fintype.card d*
      (volume (tube (region D) R (2*reach d*r/L))).toReal) =
      L*(volume (tube (region D) R (2*reach d*r/L))).toReal := by
    unfold areaInv
    field_simp
  rw [e]
  apply (mul_le_mul_of_nonneg_left ht pos.le).trans
  apply le_of_eq
  field_simp

end Lattice.CropTube
