module

public import Lattice.FermiDirac
public import Lattice.ColdVariance

/-!
# First variation from the smooth spatial model
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real UnitAddTorus
open scoped Classical Pointwise RealInnerProductSpace Lattice.Symbol
open Continuum.Dilation Continuum.Cosine Continuum.Directions
open Continuum.SpectralBody Continuum.FirstVariation
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Lattice.Atoms Lattice.ColdVariance
namespace Lattice.CrossVariance

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}
  {S : Finset (Patch (region D))}
  {τ : Measure (Sphere (EuclideanSpace ℝ d))} [IsFiniteMeasure τ] {M : ℝ}

omit [IsFiniteMeasure τ] in
/-- Subadditivity and the local smooth model imply a global upper bound
by the directional first variation. -/
theorem loss_upper (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (model : Models (angular (region D)) τ M) (v : EuclideanSpace ℝ d) :
    loss volume (region D) v ≤ width τ v := by
  have fin : volume (region D) < ⊤ := (Atoms.size op.measurableSet).trans_lt bnd.measure_lt_top
  have t := (Continuum.MomentLimit.zoom model v).comp tendsto_natCast_atTop_atTop
  refine ge_of_tendsto t ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have np : 0 < (n:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn)
  have hm := Continuum.PositiveLoss.multiples fin n ((n:ℝ)⁻¹ • v)
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ np.ne'] at hm
  simpa only [Function.comp_apply,deficit_eq (Atoms.opened op).measurableSet fin] using hm

omit [IsFiniteMeasure τ] in
/-- The supremum of all directional slopes equals the small-shift
derivative for a smooth bounded open region. -/
theorem normals_of_model (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (model : Models (angular (region D)) τ M) : Continuum.VarianceArea.Normals (region D) τ := by
  intro v
  have upper : ∀ t : ℝ, 0 < t → loss volume (region D) (t • v) / t ≤ width τ v := by
    intro t ht
    apply (div_le_iff₀ ht).mpr
    simpa only [Continuum.Directions.scale τ _ ht.le,mul_comm (width τ v)] using
      loss_upper op bnd model (t • v)
  have bound : BddAbove (slopes volume (region D) v) := by
    refine ⟨width τ v,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact upper t ht
  apply le_antisymm
  · refine csSup_le (available _ _ _) ?_
    rintro _ ⟨t,ht,rfl⟩
    exact upper t ht
  have fin : volume (region D) < ⊤ := (Atoms.size op.measurableSet).trans_lt bnd.measure_lt_top
  have lim := Continuum.TangentMeasure.represents model v
  rw [show (fun t : ℝ => deficit (angular (region D)) (t • v) / t) =
      fun t : ℝ => loss volume (region D) (t • v)/t from
        funext fun t => by rw [deficit_eq (Atoms.opened op).measurableSet fin]] at lim
  refine le_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact le_csSup bound ⟨t,ht,rfl⟩

theorem normals (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (smooth : Smooth (region D)) (A : Partition S) :
    Continuum.VarianceArea.Normals (region D) (halfArea A) := by
  obtain ⟨M,hM⟩ := chosen_model A op bnd smooth
  exact normals_of_model op bnd hM

end Lattice.CrossVariance
