module
public import Lattice.CropTubeSample
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical Pointwise RealInnerProductSpace
open Lattice.Crystal Lattice.Atoms Lattice.Rescale Lattice.ConvexSample
open Lattice.CropBox (Grid rect)
open Continuum.WidthOperator (Valid)
open Continuum.GraphTube (Thin)
namespace Lattice.CropTube

variable {d : Type*} [Fintype d]

theorem rect_bound {r : ℕ} {w : d → ℝ} (hw : Valid w) {i : Grid d}
    (hi : i ∈ rect r w) : ‖latticeCast i‖ ≤ 4*(r : ℝ) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro k
  have h := (Fintype.mem_piFinset.mp hi) k
  change i k ∈ Finset.Ico (0:ℤ) ⌊(r:ℝ)*w k⌋ at h
  rw [Finset.mem_Ico] at h
  have hnonneg : (0:ℝ) ≤ (i k : ℝ) := by exact_mod_cast h.1
  have hfloor : (i k : ℝ) ≤ (r:ℝ)*w k :=
    (Int.cast_le.mpr h.2.le).trans (Int.floor_le _)
  change ‖(i k : ℝ)‖ ≤ 4*(r : ℝ)
  rw [Real.norm_eq_abs,abs_of_nonneg hnonneg]
  exact hfloor.trans (by
    rw [mul_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left (hw k).2 (Nat.cast_nonneg r))

theorem shifted_rect_bound {r : ℕ} (hr : 1 ≤ r) {w : d → ℝ} (hw : Valid w)
    {θ : d → ℝ} (hθ : θ ∈ unitCell) {i : Grid d} (hi : i ∈ insert 0 (rect r w)) :
    ‖latticeCast i+θ‖ ≤ 5*(r : ℝ) := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hb : ‖latticeCast i‖ ≤ 4*(r:ℝ) := by
    rcases Finset.mem_insert.mp hi with rfl|hi
    · simp
    · exact rect_bound hw hi
  exact (norm_add_le _ _).trans (by linarith [ActiveTube.unit_bound θ hθ])

def unstable (A U : Finset (Grid d)) (m : Grid d) : Prop :=
  (∃ i ∈ insert 0 U, m+i ∈ A) ∧ (∃ j ∈ insert 0 U, m+j ∉ A)

def active (A U : Finset (Grid d)) : Finset (Grid d) :=
  ((A ×ˢ (insert 0 U)).image (fun p => p.1-p.2)).filter (unstable A U)

theorem mem_active {A U : Finset (Grid d)} {m : Grid d} :
    m ∈ active A U ↔ unstable A U m := by
  rw [active,Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · rintro ⟨⟨i,hi,hm⟩,ho⟩
    refine ⟨Finset.mem_image.mpr ⟨(m+i,i),Finset.mem_product.mpr ⟨hm,hi⟩,by simp⟩,
      ⟨⟨i,hi,hm⟩,ho⟩⟩

theorem stable {A U : Finset (Grid d)} {m : Grid d} (hm : m ∉ active A U) :
    (m ∈ A ∧ ∀ i ∈ U, m+i ∈ A) ∨ (m ∉ A ∧ ∀ i ∈ U,m+i ∉ A) := by
  have h : ¬ unstable A U m := fun he => hm (mem_active.mpr he)
  by_cases ha : m ∈ A
  · left
    refine ⟨ha,?_⟩
    intro j hj
    by_contra hj'
    exact h ⟨⟨0,Finset.mem_insert_self _ _,by simpa using ha⟩,
      ⟨j,Finset.mem_insert_of_mem hj,hj'⟩⟩
  · right
    refine ⟨ha,?_⟩
    intro i hi hii
    exact h ⟨⟨i,Finset.mem_insert_of_mem hi,hii⟩,
      ⟨0,Finset.mem_insert_self _ _,by simpa using ha⟩⟩

theorem active_bound (D : Set (d → ℝ)) (bnd : Bornology.IsBounded D)
    {R M K L : ℝ} (rad : ∀ x ∈ region D, ‖x‖ ≤ R)
    (thin : Thin (region D) (R+reach d*M) K) (p : 1 ≤ L)
    {θ : d → ℝ} (hθ : θ ∈ unitCell) {r : ℕ} (hr : 1 ≤ r)
    (hsmall : (r:ℝ) ≤ M*L) {w : d → ℝ} (hw : Valid w) :
    areaInv d L*((active (sites bnd L θ) (rect r w)).card : ℝ) ≤
      (2*reach d*K)*(r : ℝ) := by
  have pos := zero_lt_one.trans_le p
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have rp := zero_lt_one.trans_le hr'
  let T := physicalTube D (R+reach d*M) (2*reach d*(r:ℝ)/L) L
  have hc : (↑(active (sites bnd L θ) (rect r w)).card : ℝ) ≤ (volume T).toReal := by
    apply TubeCounting.card_le_volume T (tube_measurable D _ _ pos) (tube_finite D _ _ pos)
    intro m hm ψ hψ
    obtain ⟨⟨i,hi,mi⟩,j,hj,mj⟩ := mem_active.mp hm
    have hai := shifted_rect_bound hr hw hθ hi
    have haj := shifted_rect_bound hr hw hθ hj
    have hin : latticeCast m+(latticeCast i+θ) ∈ L • D := by
      rw [← add_assoc,← map_add]
      exact (sampled bnd L θ hθ _).mp mi
    have hout : latticeCast m+(latticeCast j+θ) ∉ L • D := by
      rw [← add_assoc,← map_add]
      exact fun h => mj ((sampled bnd L θ hθ _).mpr h)
    exact cover D R M rad p hr' hsmall m _ _ ψ hai haj hψ hin hout
  have area : 0 ≤ areaInv d L := by unfold areaInv; positivity
  exact (mul_le_mul_of_nonneg_left hc area).trans (normalized_volume D thin p rp)

end Lattice.CropTube
