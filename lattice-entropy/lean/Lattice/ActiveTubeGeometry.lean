module

public import Lattice.TubeCounting

/-!
# A uniform boundary tube for bounded translations

Each unstable lattice site contributes its full unit cell to an enlarged
tube around the boundary, even when the witnessing shifts range over
the maximum-norm ball of radius three.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical Pointwise RealInnerProductSpace
open Lattice.Crystal Lattice.Atoms Lattice.Rescale
open Continuum.GraphTube (tube Thin)
namespace Lattice.ActiveTube

variable {d : Type*} [Fintype d]

theorem unit_bound (θ : d → ℝ) (hθ : θ ∈ unitCell) : ‖θ‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  obtain ⟨a,b⟩ := hθ i (Set.mem_univ i)
  rw [Real.norm_eq_abs,abs_of_nonneg a]
  exact b.le

/-- A Euclidean displacement sufficient for any two maximum-norm
translations of size at most three. -/
def reach (d : Type*) [Fintype d] : ℝ := 6*TubeCounting.cellDiameter d

theorem reach_pos (d : Type*) [Fintype d] : 0 < reach d :=
  mul_pos (by norm_num) TubeCounting.cellDiameter_pos

theorem shift_bound (u v : d → ℝ) (hu : ‖u‖ ≤ 3) (hv : ‖v‖ ≤ 3) :
    ‖(WithLp.toLp 2 (u-v) : EuclideanSpace ℝ d)‖ ≤ reach d := by
  rw [EuclideanSpace.norm_eq,Real.sqrt_le_iff]
  refine ⟨(reach_pos d).le,?_⟩
  have h (i : d) : ‖u i-v i‖ ≤ 6 :=
    (norm_sub_le _ _).trans (by linarith [norm_le_pi_norm u i,norm_le_pi_norm v i])
  calc
    _ ≤ ∑ i : d, (6:ℝ)^2 := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [WithLp.ofLp_toLp,Pi.sub_apply]
      exact pow_le_pow_left₀ (norm_nonneg _) (h i) _
    _ = (Fintype.card d : ℝ)*36 := by norm_num [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (reach d)^2 := by
      unfold reach TubeCounting.cellDiameter
      nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card d)),
        Real.sqrt_nonneg (Fintype.card d : ℝ)]

theorem point_dist {L : ℝ} (p : 0 < L) (m : d → ℤ)
    (u v : d → ℝ) (hu : ‖u‖ ≤ 3) (hv : ‖v‖ ≤ 3) :
    dist (TubeCounting.point L m u) (TubeCounting.point L m v) ≤ reach d/L := by
  rw [dist_eq_norm,TubeCounting.point,TubeCounting.point,← WithLp.toLp_sub,← smul_sub,
    add_sub_add_left_eq_sub,WithLp.toLp_smul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr p.le),div_eq_mul_inv,mul_comm (reach d)]
  exact mul_le_mul_of_nonneg_left (shift_bound u v hu hv) (inv_nonneg.mpr p.le)

/-- The enlarged tube in physical sample coordinates. -/
def enlargedTube (D : Set (d → ℝ)) (R L : ℝ) : Set (d → ℝ) :=
  L • ((WithLp.toLp 2 : (d → ℝ) → EuclideanSpace ℝ d) ⁻¹'
    tube (region D) (R+reach d) (2*reach d/L))

theorem tube_measurable (D : Set (d → ℝ)) (R : ℝ) {L : ℝ} (p : 0 < L) :
    MeasurableSet (enlargedTube D R L) := by
  unfold enlargedTube
  have e : L • ((WithLp.toLp 2 : (d → ℝ) → EuclideanSpace ℝ d) ⁻¹'
      tube (region D) (R+reach d) (2*reach d/L)) =
      (fun x : d → ℝ => L⁻¹ • x) ⁻¹' ((WithLp.toLp 2 : (d → ℝ) → EuclideanSpace ℝ d) ⁻¹'
      tube (region D) (R+reach d) (2*reach d/L)) := by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem₀ p.ne']
    rfl
  rw [e]
  apply MeasurableSet.preimage _ (by fun_prop)
  exact ((Continuum.GraphTube.compact _ _ _).measurableSet).preimage
    (PiLp.continuous_toLp 2 (fun _ : d => ℝ)).measurable

theorem tube_volume (D : Set (d → ℝ)) (R : ℝ) {L : ℝ} (p : 0 < L) :
    volume (enlargedTube D R L) =
      ENNReal.ofReal (L ^ Fintype.card d) *
      volume (tube (region D) (R+reach d) (2*reach d/L)) := by
  unfold enlargedTube
  rw [Measure.addHaar_smul_of_nonneg volume p.le,Module.finrank_pi]
  congr 1
  exact (PiLp.volume_preserving_toLp d).measure_preimage
    (Continuum.GraphTube.compact _ _ _).measurableSet.nullMeasurableSet

theorem tube_finite (D : Set (d → ℝ)) (R : ℝ) {L : ℝ} (p : 0 < L) :
    volume (enlargedTube D R L) < ⊤ := by
  rw [tube_volume D R p]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Continuum.GraphTube.finite _ _ _).lt_top

/-- All points in the unit cell of a single unstable site belong to the
enlarged tube, regardless of the two witnessing translations. -/
theorem cover (D : Set (d → ℝ)) (R : ℝ)
    (radius : ∀ x ∈ region D, ‖x‖ ≤ R) {L : ℝ} (p : 1 ≤ L)
    (m : d → ℤ) (u v ψ : d → ℝ) (hu : ‖u‖ ≤ 3) (hv : ‖v‖ ≤ 3)
    (hψ : ψ ∈ unitCell)
    (inside : latticeCast m+u ∈ L • D)
    (outside : latticeCast m+v ∉ L • D) :
    latticeCast m+ψ ∈ enlargedTube D R L := by
  have pos := zero_lt_one.trans_le p
  have hi := (TubeCounting.point_mem pos m u).mpr inside
  have ho := fun h => outside ((TubeCounting.point_mem pos m v).mp h)
  have cross := Continuum.TubeVariation.crossing hi ho (radius _ hi)
    (point_dist pos m v u hv hu)
  obtain ⟨_,z,hz,distz⟩ := cross
  have hψ' : ‖ψ‖ ≤ 3 := (unit_bound ψ hψ).trans (by norm_num)
  have bound : reach d/L ≤ reach d := div_le_self (reach_pos d).le p
  rw [enlargedTube,mem_smul_set_iff_inv_smul_mem₀ pos.ne']
  change TubeCounting.point L m ψ ∈ tube (region D) (R+reach d) (2*reach d/L)
  refine ⟨?_,z,hz,?_⟩
  · have a := dist_triangle (TubeCounting.point L m ψ) (TubeCounting.point L m u)
      (0 : EuclideanSpace ℝ d)
    simp only [dist_zero_right] at a
    linarith [point_dist pos m ψ u hψ' hu,radius _ hi]
  · have a := dist_triangle (TubeCounting.point L m ψ) (TubeCounting.point L m u) z
    rw [mul_div_assoc]
    linarith [point_dist pos m ψ u hψ' hu,distz]

theorem normalized_volume (D : Set (d → ℝ)) {R K L : ℝ}
    (thin : Thin (region D) (R+reach d) K) (p : 1 ≤ L) :
    areaInv d L*(volume (enlargedTube D R L)).toReal ≤ 2*reach d*K := by
  have pos := zero_lt_one.trans_le p
  have ht := thin.2 (2*reach d/L) (by positivity [reach_pos d])
  rw [tube_volume D R pos,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  have e : areaInv d L*(L^Fintype.card d*
      (volume (tube (region D) (R+reach d) (2*reach d/L))).toReal) =
      L*(volume (tube (region D) (R+reach d) (2*reach d/L))).toReal := by
    unfold areaInv
    field_simp
  rw [e]
  apply (mul_le_mul_of_nonneg_left ht pos.le).trans
  apply le_of_eq
  field_simp

end Lattice.ActiveTube
