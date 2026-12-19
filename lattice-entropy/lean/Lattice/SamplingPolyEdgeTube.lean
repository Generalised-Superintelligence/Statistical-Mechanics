module

public import Lattice.SamplingPolyTurns

@[expose] public section

noncomputable section
open Set Filter Topology Metric MeasureTheory InnerProductSpace
open scoped Classical Pointwise InnerProductSpace
open Lattice.Crystal Lattice.Atoms Lattice.Rescale Lattice.ConvexSample

namespace Lattice.SamplingPoly

variable {d : Type*} [Fintype d]

abbrev Face (d : Type*) := E d × ℝ

def pairs (F : Finset (Face d)) : Finset (Face d × Face d) :=
  (F ×ˢ F).filter fun p => p.1 ≠ p.2

def edges (F : Finset (Face d)) (R t : ℝ) : Set (E d) :=
  ⋃ p ∈ pairs F, twoSlabs p.1.1 p.2.1 p.1.2 p.2.2 R t

theorem edges_measurable (F : Finset (Face d)) (R t : ℝ) :
    MeasurableSet (edges F R t) :=
  MeasurableSet.biUnion (pairs F).finite_toSet.countable (fun p _ =>
    twoSlabs_measurable p.1.1 p.2.1 p.1.2 p.2.2 R t)

theorem edges_finite (F : Finset (Face d)) (R t : ℝ) : volume (edges F R t) ≠ ⊤ := by
  apply measure_ne_top_of_subset _ (s := closedBall 0 R) measure_closedBall_lt_top.ne
  intro x hx
  obtain ⟨p,hp⟩ := Set.mem_iUnion.mp hx
  exact (Set.mem_iUnion.mp hp).2.1

theorem edges_quadratic (F : Finset (Face d)) (hF : ∀ f ∈ F, ‖f.1‖ = 1)
    (distinct : ∀ f ∈ F, ∀ g ∈ F, f ≠ g → hyperplane f ≠ hyperplane g)
    (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t > 0, (volume (edges F R t)).toReal ≤ K*t^2 := by
  have one (p : Face d × Face d) (hp : p ∈ pairs F) :
      ∃ K : ℝ, 0 ≤ K ∧ ∀ t > 0,
        (volume (twoSlabs p.1.1 p.2.1 p.1.2 p.2.2 R t)).toReal ≤ K*t^2 := by
    obtain ⟨hf,hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨hf,hg⟩ := Finset.mem_product.mp hf
    exact distinct_slabs (hF _ hf) (hF _ hg) (distinct _ hf _ hg hne) R
  choose K hK H using one
  let J := fun p : Face d × Face d => if hp : p ∈ pairs F then K p hp else 0
  have hJ (p : Face d × Face d) (hp : p ∈ pairs F) : 0 ≤ J p := by
    simp [J,hp,hK]
  refine ⟨∑ p ∈ pairs F, J p,Finset.sum_nonneg hJ,?_⟩
  intro t ht
  calc
    _ ≤ ∑ p ∈ pairs F, (volume (twoSlabs p.1.1 p.2.1 p.1.2 p.2.2 R t)).toReal :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ p ∈ pairs F, J p*t^2 := by
      apply Finset.sum_le_sum
      intro p hp
      simpa [J,hp] using H p hp t ht
    _ = _ := by rw [Finset.sum_mul]

/-- The edge neighborhood, in unscaled sampling coordinates. -/
def edgeTube (F : Finset (Face d)) (R r L : ℝ) : Set (d → ℝ) :=
  L • ((WithLp.toLp 2 : (d → ℝ) → E d) ⁻¹' edges F R (r/L))

theorem edgeTube_measurable (F : Finset (Face d)) (R r : ℝ) {L : ℝ} (p : 0 < L) :
    MeasurableSet (edgeTube F R r L) := by
  unfold edgeTube
  have eq : L • ((WithLp.toLp 2 : (d → ℝ) → E d) ⁻¹' edges F R (r/L)) =
      (fun x : d → ℝ => L⁻¹ • x) ⁻¹' ((WithLp.toLp 2 : (d → ℝ) → E d) ⁻¹'
        edges F R (r/L)) := by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem₀ p.ne']
    rfl
  rw [eq]
  exact ((edges_measurable F R _).preimage
    (PiLp.continuous_toLp 2 (fun _ : d => ℝ)).measurable).preimage (by fun_prop)

theorem edgeTube_volume (F : Finset (Face d)) (R r : ℝ) {L : ℝ} (p : 0 < L) :
    volume (edgeTube F R r L) = ENNReal.ofReal (L^Fintype.card d) *
      volume (edges F R (r/L)) := by
  unfold edgeTube
  rw [Measure.addHaar_smul_of_nonneg volume p.le,Module.finrank_pi]
  congr 1
  exact (PiLp.volume_preserving_toLp d).measure_preimage
    (edges_measurable F R _).nullMeasurableSet

theorem edgeTube_finite (F : Finset (Face d)) (R r : ℝ) {L : ℝ} (p : 0 < L) :
    volume (edgeTube F R r L) < ⊤ := by
  rw [edgeTube_volume F R r p]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (edges_finite F R _).lt_top

theorem normalized_edges {F : Finset (Face d)} {R r K L : ℝ}
    (bound : ∀ t > 0, (volume (edges F R t)).toReal ≤ K*t^2)
    (hr : 0 < r) (p : 0 < L) :
    areaInv d L*(volume (edgeTube F R r L)).toReal ≤ K*r^2/L := by
  have hvol := bound (r/L) (div_pos hr p)
  rw [edgeTube_volume F R r p,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  have eq : areaInv d L * (L^Fintype.card d*(volume (edges F R (r/L))).toReal) =
      L*(volume (edges F R (r/L))).toReal := by unfold areaInv; field_simp
  rw [eq]
  refine (mul_le_mul_of_nonneg_left hvol p.le).trans_eq ?_
  field_simp

end Lattice.SamplingPoly
