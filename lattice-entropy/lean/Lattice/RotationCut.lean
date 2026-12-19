module

public import Lattice.RotationDirections
public import Lattice.ColdVariance

/-!
# Rotating a cut preserves its boundary class and its translation losses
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
open Continuum.GraphWindow (Smooth Graph Patch)
open Continuum.GraphWeights (Partition)
open Continuum.Dilation (leave loss)
open Lattice.ColdVariance (halfArea)
namespace Lattice.RotationCut

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem pullback {D : Set E} (sm : Smooth D) (u : E ≃ₗᵢ[ℝ] E) : Smooth (u ⁻¹' D) := by
  intro x hx
  have hu : u x ∈ frontier D := by
    change x ∈ u.toHomeomorph ⁻¹' frontier D
    rwa [u.toHomeomorph.preimage_frontier]
  obtain ⟨G,d,s⟩ := sm _ hu
  let H : Graph E := {
    e := u.symm G.e
    unit := by rw [u.symm.norm_map,G.unit]
    g := G.g ∘ u
    continuous := G.continuous.comp u.continuous
    height := fun y t => by
      rw [Function.comp_apply,map_add,map_smul,u.apply_symm_apply,G.height]
      rfl }
  exact ⟨H,d.comp x u.contDiff.contDiffAt,u.continuousAt.eventually s⟩

theorem preserve [MeasurableSpace E] [BorelSpace E] {D : Set E}
    (m : MeasurableSet D) (u : E ≃ₗᵢ[ℝ] E) (v : E) :
    loss volume (u ⁻¹' D) v = loss volume D (u v) := by
  have e : leave (u ⁻¹' D) v = u ⁻¹' leave D (u v) := by
    ext x
    simp only [leave,Set.mem_sdiff,mem_preimage,map_add]
  have ml : MeasurableSet (leave D (u v)) :=
    m.diff (m.preimage (measurable_const.add measurable_id))
  rw [loss,loss,e,Measure.real,Measure.real,
    u.measurePreserving.measure_preimage ml.nullMeasurableSet]

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}

abbrev Space (d : Type*) := EuclideanSpace ℝ d

def coordinates (u : Rotation (Space d)) : (d → ℝ) ≃L[ℝ] (d → ℝ) :=
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : d => ℝ)
  (e.symm.trans (act u).toContinuousLinearEquiv).trans e

def rotate (u : Rotation (Space d)) (D : Set (d → ℝ)) :=
  (coordinates u).symm ⁻¹' D

theorem region_eq (u : Rotation (Space d)) (D : Set (d → ℝ)) :
    region (rotate u D) = (act u).symm ⁻¹' region D := rfl

theorem smooth (u : Rotation (Space d)) (sm : Smooth (region D)) :
    Smooth (region (rotate u D)) := by
  rw [region_eq]
  exact pullback sm _

theorem op (u : Rotation (Space d)) (o : IsOpen D) : IsOpen (rotate u D) :=
  o.preimage (coordinates u).symm.continuous

theorem bounded (u : Rotation (Space d)) (b : Bornology.IsBounded D) :
    Bornology.IsBounded (rotate u D) := by
  have k := b.isCompact_closure.image (coordinates u).continuous
  refine k.isBounded.subset ?_
  exact fun x hx => ⟨(coordinates u).symm x,subset_closure hx,(coordinates u).apply_symm_apply _⟩

theorem inhabited (u : Rotation (Space d)) (n : D.Nonempty) : (rotate u D).Nonempty := by
  obtain ⟨x,hx⟩ := n
  exact ⟨coordinates u x,by simpa [rotate] using hx⟩

#print axioms smooth
#print axioms preserve

end Lattice.RotationCut
