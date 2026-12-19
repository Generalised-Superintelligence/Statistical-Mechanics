module

public import Lattice.RotationCut
public import Lattice.TangentLaw

/-!
# Rotation covariance of projected widths without any matching of boundary charts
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
open Lattice.RotationCut (Space rotate)
open Lattice.TangentNull (FlatWidth)
namespace Lattice.RotationWidth

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}
    {U : Finset (Patch (region D))}

theorem approximate (A : Partition U) (o : IsOpen D) (b : Bornology.IsBounded D)
    (s : Smooth (region D)) :
    ∃ K : ℝ, ∀ x, |loss volume (region D) x - width (halfArea A) x| ≤ K*‖x‖^2 := by
  obtain ⟨K,m⟩ := ColdVariance.chosen_model A o b s
  have fin : volume (region D) < ⊤ := (Atoms.size o.measurableSet).trans_lt b.measure_lt_top
  refine ⟨K,fun x => ?_⟩
  have t := m.residue x
  rwa [Continuum.SpectralBody.deficit_eq (Atoms.opened o).measurableSet fin] at t

theorem equivariant (A : Partition U) (o : IsOpen D) (b : Bornology.IsBounded D)
    (s : Smooth (region D)) (u : Rotation (Space d))
    {V : Finset (Patch (region (rotate u D)))} (B : Partition V) (v : Space d) :
    width (halfArea B) v = width (halfArea A) ((act u).symm v) := by
  obtain ⟨K,h⟩ := approximate A o b s
  obtain ⟨M,r⟩ := approximate B (RotationCut.op u o) (RotationCut.bounded u b)
    (RotationCut.smooth u s)
  apply sub_eq_zero.mp
  apply RootBorel.tiny (C := (M+K)*‖v‖^2)
  intro ε p
  have a := r (ε • v)
  have eq : loss volume (region (rotate u D)) (ε • v) =
      loss volume (region D) ((act u).symm (ε • v)) :=
    RotationCut.preserve (Atoms.opened o).measurableSet (act u).symm _
  rw [eq] at a
  have f := (abs_sub_le (width (halfArea B) (ε • v))
    (loss volume (region D) ((act u).symm (ε • v)))
    (width (halfArea A) ((act u).symm (ε • v)))).trans
      (add_le_add ((abs_sub_comm _ _).trans_le a) (h _))
  rw [(act u).symm.norm_map, map_smul, Continuum.Directions.scale _ _ p.le,
    Continuum.Directions.scale _ _ p.le,← mul_sub,abs_mul,abs_of_pos p,
    norm_smul,Real.norm_eq_abs,abs_of_pos p] at f
  apply le_of_mul_le_mul_left _ p
  exact f.trans (le_of_eq (by ring))

theorem flat (A : Partition U) (o : IsOpen D) (b : Bornology.IsBounded D)
    (s : Smooth (region D)) :
    ∀ᵐ u : Rotation (Space d) ∂haar _, ∀ {V : Finset (Patch (region (rotate u D)))}
      (B : Partition V), ∀ h : d → ℤ, h ≠ 0 → FlatWidth (halfArea B) h := by
  filter_upwards [RotationDirections.common (halfArea A)] with u hu
  intro V B h ne v
  have z := TangentWidth.zero (hu h ne) ((act u).symm (vec v))
  apply z.congr
  intro k
  simp only [TangentWidth.excess,equivariant A o b s u B,map_add,map_sub,map_smul]

#print axioms flat

end Lattice.RotationWidth
