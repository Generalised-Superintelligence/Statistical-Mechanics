module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The group of orientation-preserving real linear isometries
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical ENNReal NNReal
open scoped RealInnerProductSpace InnerProductSpace
namespace Lattice.RotationGroup

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

abbrev Orth := ↥(unitary (E →L[ℝ] E))

def determinant : Orth E →* ℝ where
  toFun u := u.val.det
  map_one' := map_one (LinearMap.det : (E →ₗ[ℝ] E) →* ℝ)
  map_mul' u v := map_mul LinearMap.det u.val.toLinearMap v.val.toLinearMap

abbrev Rotation := ↥(determinant E).ker

theorem compact_orth : CompactSpace (Orth E) := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : E →L[ℝ] E) 1).of_isClosed_subset isClosed_unitary ?_
  intro u hu
  rw [Metric.mem_closedBall,dist_zero_right]
  exact u.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]
    exact (Unitary.norm_map (⟨u,hu⟩ : Orth E) x).le

instance compact : CompactSpace (Rotation E) := by
  have := compact_orth E
  have c : Continuous (determinant E) :=
    ContinuousLinearMap.continuous_det.comp continuous_subtype_val
  apply isCompact_iff_compactSpace.mp
  exact (isClosed_eq c (continuous_const (y := (1:ℝ)))).isCompact

scoped instance measurable : MeasurableSpace (Rotation E) := borel (Rotation E)

scoped instance borel_space : BorelSpace (Rotation E) := ⟨rfl⟩

def haar : Measure (Rotation E) := Measure.haar

instance haar_finite : IsFiniteMeasure (haar E) := by
  unfold haar
  infer_instance

instance haar_invariant : (haar E).IsMulLeftInvariant := by
  unfold haar
  infer_instance

theorem haar_nonzero : haar E ≠ 0 := by
  unfold haar
  exact NeZero.ne _

variable {E}

def act (u : Rotation E) : E ≃ₗᵢ[ℝ] E := Unitary.linearIsometryEquiv u.val

theorem det (u : Rotation E) : LinearMap.det (act u).toLinearMap = 1 :=
  MonoidHom.mem_ker.mp u.property

theorem mul (u v : Rotation E) (x : E) : act (u*v) x = act u (act v x) := rfl

theorem inv (u : Rotation E) : act u⁻¹ = (act u).symm := by
  change Unitary.linearIsometryEquiv u.val⁻¹ = _
  rw [map_inv]
  rfl

theorem continuous_apply :
    Continuous (fun z : Rotation E × E => act z.1 z.2) := by
  change Continuous (fun z : Rotation E × E => z.1.val.val z.2)
  fun_prop

#print axioms det
#print axioms haar_nonzero

end Lattice.RotationGroup
