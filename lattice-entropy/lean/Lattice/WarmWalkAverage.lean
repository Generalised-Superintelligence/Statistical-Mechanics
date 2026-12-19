module

public import Lattice.WarmWalkAverageIntegral
public import Lattice.WarmWalkAverageAlgebra

/-!
# Full weighted Spitzer identity for the boundary coefficient
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Topology Filter
open scoped Classical BigOperators ENNReal Lattice.Symbol
open Continuum.Directions
open Continuum.GraphWindow (Patch)
open Continuum.GraphWeights (Partition)
open Continuum.GraphArea (area)
open Lattice.Atoms Lattice.Symbol
namespace Lattice.WarmWalkAverage

variable {d : Type*} [Fintype d]
variable {U : Set (EuclideanSpace ℝ d)} {S : Finset (Patch U)}

/-- The full complex-weighted closed-walk series with first moment
reduces to the width of partial displacements. -/
theorem identity {a : UnitAddTorus d → ℝ}
    (hc : Summable (fun h => (1+‖vec h‖)*‖coeff a h‖)) (A : Partition S) (n : ℕ) :
    (∑' z : Fin n → d → ℤ, if ∑ i, z i = 0 then ColdWalk.mass (coeff a) z *
      (↑(∫ u, MultiLoss.peak (ColdLoss.vectors z (WarmWalk.blocks n)) u ∂area A):ℂ) else 0) =
      ∑ k ∈ Finset.Ico 1 n, (k:ℂ)⁻¹ *
        ∑' z : Fin n → d → ℤ, if ∑ i, z i = 0 then ColdWalk.mass (coeff a) z *
          (↑(width (ColdVariance.halfArea A) (vec (∑ i, if i.val<k then z i else 0))):ℂ) else 0 := by
  let c := coeff a
  let P := fun z : Fin n → (d → ℤ) =>
    (↑(∫ u, MultiLoss.peak (ColdLoss.vectors z (WarmWalk.blocks n)) u ∂area A):ℂ)
  let W := fun k (z : Fin n → (d → ℤ)) =>
    (↑(width (ColdVariance.halfArea A) (vec (partialSum z k))):ℂ)
  let _ : IsFiniteMeasure (area A) := Continuum.GraphArea.area_finite A
  let _ : IsFiniteMeasure (ColdVariance.halfArea A) := ColdVariance.halfArea_finite A
  have hp : @Continuum.BlockRotation.partitions (Fin n) (Classical.decEq _) Finset.univ =
      @Continuum.BlockRotation.partitions (Fin n) (instDecidableEqFin n) Finset.univ :=
    congrArg (fun e => @Continuum.BlockRotation.partitions (Fin n) e Finset.univ) (Subsingleton.elim _ _)
  have hl : WarmWalk.blocks n ∈ @Continuum.BlockRotation.partitions (Fin n) (Classical.decEq _) Finset.univ := by
    rw [hp]
    exact WarmWalk.blocks_partition n
  have hP : Summable (fun z => closedWeight c z * P z) :=
    peak_summable hc (WarmWalk.blocks n) hl (area A)
  have hW (k : ℕ) : Summable (fun z => closedWeight c z * W k z) :=
    width_summable hc n k (ColdVariance.halfArea A)
  have eq (z : Fin n → d → ℤ) (hz : ∑ i, z i = 0) :
      (∑ σ : Equiv.Perm (Fin n), P (permute σ z)) =
        ∑ k ∈ Finset.Ico 1 n, (k:ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), W k (permute σ z) := by
    have h := congrArg Complex.ofReal (integrated_peak A z hz)
    push_cast at h
    exact h
  have ep : @Finset.univ (Equiv.Perm (Fin n))
      (@Equiv.instFintype (Fin n) (Fin n) (Classical.decEq _) (Classical.decEq _) (Fin.fintype n) (Fin.fintype n)) =
      (Finset.univ : Finset (Equiv.Perm (Fin n))) := by
    ext σ
    simp
  have result : (∑' z, closedWeight c z*P z) =
      ∑ k ∈ Finset.Ico 1 n, (k:ℂ)⁻¹ * ∑' z, closedWeight c z*W k z := by
    refine average_identity (Finset.Ico 1 n) (fun k => (k:ℂ)⁻¹) c P W hP (fun k _ => hW k) ?_
    intro z hz
    rw [ep]
    exact eq z hz
  simpa only [c,P,W,closedWeight,partialSum,ite_mul,zero_mul] using result

end Lattice.WarmWalkAverage
