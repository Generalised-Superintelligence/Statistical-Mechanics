module
public import Lattice.CropTubeGeometry
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical Pointwise RealInnerProductSpace
open Lattice.Crystal Lattice.Atoms Lattice.Rescale Lattice.ConvexSample
namespace Lattice.CropTube

variable {d : Type*} [Fintype d]

theorem sample_norm {D : Set (d → ℝ)} (bnd : Bornology.IsBounded D)
    {R L : ℝ} (rad : ∀ x ∈ D, ‖x‖ ≤ R) (p : 0 ≤ L)
    {θ : d → ℝ} (hθ : θ ∈ unitCell) {m : d → ℤ} (hm : m ∈ sites bnd L θ) :
    ‖latticeCast m+θ‖ ≤ L*R := by
  obtain ⟨x,hx,he⟩ := (sampled bnd L θ hθ m).mp hm
  rw [← he,norm_smul,Real.norm_eq_abs,abs_of_nonneg p]
  exact mul_le_mul_of_nonneg_left (rad x hx) p

theorem sample_card (D : Set (d → ℝ)) (bnd : Bornology.IsBounded D)
    {R : ℝ} (rad : ∀ x ∈ D, ‖x‖ ≤ R) {L : ℝ} (p : 1 ≤ L)
    {θ : d → ℝ} (hθ : θ ∈ unitCell) :
    areaInv d L*((sites bnd L θ).card : ℝ) ≤
      L*(volume (closedBall (0 : d → ℝ) (R+2))).toReal := by
  let K := closedBall (0 : d → ℝ) (R+2)
  have pos := zero_lt_one.trans_le p
  have hK : IsCompact K := isCompact_closedBall _ _
  have hLK : IsCompact (L • K) := hK.smul L
  have hcover : ∀ m ∈ sites bnd L θ, ∀ ψ ∈ unitCell, latticeCast m+ψ ∈ L • K := by
    intro m hm ψ hψ
    rw [mem_smul_set_iff_inv_smul_mem₀ pos.ne']
    change dist (L⁻¹ • (latticeCast m+ψ)) 0 ≤ R+2
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr pos.le),
      ← div_eq_inv_mul,div_le_iff₀ pos]
    have h₁ := sample_norm bnd rad pos.le hθ hm
    have h₂ : ‖ψ-θ‖ ≤ 2 := (norm_sub_le _ _).trans
      (by linarith [ActiveTube.unit_bound ψ hψ,ActiveTube.unit_bound θ hθ])
    have h₃ : ‖latticeCast m+ψ‖ ≤ L*R + 2 := by
      rw [show latticeCast m+ψ = (latticeCast m+θ)+(ψ-θ) by abel]
      exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
    linarith
  have hcard := TubeCounting.card_le_volume (L • K) hLK.measurableSet
    hLK.measure_lt_top _ hcover
  have area : 0 ≤ areaInv d L := by unfold areaInv; positivity
  refine (mul_le_mul_of_nonneg_left hcard area).trans_eq ?_
  rw [Measure.addHaar_smul_of_nonneg volume pos.le,Module.finrank_pi,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  unfold areaInv
  field_simp
  rfl

theorem difference_bound {D : Set (d → ℝ)} (bnd : Bornology.IsBounded D)
    {R L : ℝ} (rad : ∀ x ∈ D, ‖x‖ ≤ R) (p : 1 ≤ L)
    {θ : d → ℝ} (hθ : θ ∈ unitCell) {m i j : d → ℤ}
    (hi : m+i ∈ sites bnd L θ) (hj : m+j ∈ sites bnd L θ) (k : d) :
    (j k : ℝ)-(i k : ℝ) ≤ 2*R*L := by
  have hp : 0 ≤ L := zero_le_one.trans p
  have h₁ := (norm_le_pi_norm (latticeCast (m+i)+θ) k).trans
    (sample_norm bnd rad hp hθ hi)
  have h₂ := (norm_le_pi_norm (latticeCast (m+j)+θ) k).trans
    (sample_norm bnd rad hp hθ hj)
  change ‖((m+i) k : ℝ)+θ k‖ ≤ L*R at h₁
  change ‖((m+j) k : ℝ)+θ k‖ ≤ L*R at h₂
  simp only [Pi.add_apply,Int.cast_add,Real.norm_eq_abs,abs_le] at h₁ h₂
  linarith [h₁.1,h₂.2]

end Lattice.CropTube
