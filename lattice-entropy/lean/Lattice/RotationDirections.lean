module

public import Lattice.RotationNull
public import Lattice.TangentWidth
public import Lattice.Atoms

/-!
# A common full-measure set of rotations for all lattice directions
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical ENNReal NNReal
open scoped RealInnerProductSpace InnerProductSpace
open Lattice.RotationGroup
open Continuum.Directions (Sphere width)
open Lattice.TangentWidth (NoTie)
open Lattice.Atoms (vec region)
namespace Lattice.RotationDirections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

theorem direction (σ : Measure (Sphere E)) [IsFiniteMeasure σ] {h : E} (ne : h ≠ 0) :
    ∀ᵐ u : Rotation E ∂haar E, NoTie σ ((act u).symm h) := by
  let P := fun (v : Sphere E) (u : Rotation E) => ⟪(v:E),(act u).symm h⟫ ≠ 0
  have m : MeasurableSet {x : Sphere E × Rotation E | P x.1 x.2} := by
    have t : Continuous (fun x : Sphere E × Rotation E => (act x.2).symm h) := by
      simp only [← RotationGroup.inv]
      exact continuous_apply.comp (continuous_snd.inv.prodMk continuous_const)
    have r : Continuous (fun x : Sphere E × Rotation E => (x.1:E)) :=
      continuous_subtype_val.comp continuous_fst
    exact (isOpen_ne_fun (r.inner t) continuous_const).measurableSet
  refine (Measure.ae_ae_comm (p := P) m).mp (Eventually.of_forall fun v => ?_)
  exact RotationNull.inverse (norm_ne_zero_iff.mp (by
    rw [Continuum.Directions.unit]; norm_num)) ne

variable {d : Type*} [Fintype d]

omit [Fintype d] in
theorem lattice_ne {h : d → ℤ} (ne : h ≠ 0) : vec h ≠ 0 := by
  intro z
  apply ne
  ext i
  have e := congrArg (fun v : EuclideanSpace ℝ d => v i) z
  simpa [vec,Lattice.Crystal.latticeCast] using e

theorem common (σ : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure σ] :
    ∀ᵐ u : Rotation (EuclideanSpace ℝ d) ∂haar _, ∀ h : d → ℤ, h ≠ 0 →
      NoTie σ ((act u).symm (vec h)) := by
  apply ae_all_iff.mpr
  intro h
  by_cases z : h = 0
  · simp [z]
  · exact (direction σ (lattice_ne z)).mono fun _ a _ => a

#print axioms common

end Lattice.RotationDirections
