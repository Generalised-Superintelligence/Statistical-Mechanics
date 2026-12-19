module

public import Lattice.PatternAverageSpatial

/-! Exact dyadic scaling of the shift-averaged finite pattern statistic. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical Pointwise
open Lattice.Crystal Lattice.Pattern Lattice.ConvexSample
namespace Lattice.PatternAverage

variable {d : Type*} [Fintype d]

omit [Fintype d] in
theorem spatial_dyadic (D : Set (E d)) (L : ℝ) (q : Finset (G d) → ℝ)
    (B : Finset (G d)) (x : E d) :
    spatialValue ((2*L) • D) q B (fun i => i+i) ((2:ℝ) • x) =
      spatialValue (L • D) q B id x := by
  have hP : ∀ z : E d, (2:ℝ) • z ∈ (2*L) • D ↔ z ∈ L • D := by
    intro z
    rw [← smul_smul,smul_mem_smul_set_iff₀ (by norm_num : (2:ℝ) ≠ 0)]
  have hp : spatialPattern ((2*L) • D) B (fun i => i+i) ((2:ℝ) • x) =
      spatialPattern (L • D) B id x := by
    ext i
    simp only [spatialPattern,Finset.mem_filter,id_eq,map_add,← two_smul ℝ,← smul_add,hP]
  simp only [spatialValue,hp,hP]

theorem mean_dyadic {D : Set (E d)} (op : IsOpen D) (bnd : Bornology.IsBounded D)
    {L : ℝ} (p : 0<L) (q : Finset (G d) → ℝ) (hq : q ∅=0) (B : Finset (G d)) :
    ShiftTrace.mean (Pattern.score q B (fun i => i+i)) (sites bnd (2*L)) =
      (2:ℝ)^Fintype.card d * ShiftTrace.mean (Pattern.score q B id) (sites bnd L) := by
  rw [mean_eq op bnd (by positivity : 0<2*L) q hq B,
    mean_eq op bnd p q hq B id]
  let f := spatialValue ((2*L) • D) q B (fun i => i+i)
  have h := Measure.integral_comp_smul_of_nonneg
      (volume : Measure (E d)) f (2:ℝ) (hR := by norm_num)
  simp only [Module.finrank_pi,smul_eq_mul] at h
  have he : (fun x => f ((2:ℝ) • x)) = spatialValue (L • D) q B id := by
    funext x
    exact spatial_dyadic D L q B x
  rw [he] at h
  change (∫ x, f x) = _
  rw [h]
  field_simp

#print axioms mean_dyadic

end Lattice.PatternAverage
