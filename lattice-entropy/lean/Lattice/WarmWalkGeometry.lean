module

public import Lattice.ColdMeanNormalized
public import Lattice.SiteTraceMatrix

/-!
# Singleton block partitions and ordinary matrix powers
-/

@[expose] public section
noncomputable section
open Set MeasureTheory UnitAddTorus
open scoped Classical BigOperators
open Continuum.BlockRotation
open Lattice.Crystal Lattice.Symbol
namespace Lattice.WarmWalk

def blocks (n : ℕ) : List (Finset (Fin n)) := (List.finRange n).map (fun i => {i})

theorem blocks_partition (n : ℕ) : blocks n ∈ partitions (Finset.univ : Finset (Fin n)) := by
  apply (member _ _).mpr
  refine ⟨?_,?_,?_⟩
  · rw [blocks,List.pairwise_map]
    exact (List.nodup_finRange n).imp (fun hij => Finset.disjoint_singleton.mpr hij)
  · intro b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    exact ⟨Finset.singleton_nonempty _,Finset.subset_univ _⟩
  · intro i _
    exact ⟨{i},List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,Finset.mem_singleton_self _⟩

theorem blocks_length (n : ℕ) : (blocks n).length = n := by simp [blocks]

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

theorem matrixProduct_blocks (ha : Occupation a) (hc : Summable (fun h => ‖coeff a h‖))
    (A : Finset (d → ℤ)) (n : ℕ) :
    ColdWalk.matrixProduct (coeff a) A (blocks n) = (compression (coeff a) A)^n := by
  rw [ColdMean.matrixProduct_coeff ha hc,blocks,List.map_map]
  have he : (fun i : Fin n => compression (coeff (fun t => a t ^ ({i}:Finset (Fin n)).card)) A) =
      fun _ => compression (coeff a) A := by funext i; simp
  change ((List.finRange n).map (fun i : Fin n => compression (coeff (fun t => a t ^ ({i}:Finset (Fin n)).card)) A)).prod = _
  rw [he]
  change ((List.finRange n).map (Function.const (Fin n) (compression (coeff a) A))).prod = _
  rw [List.map_const,List.length_finRange,List.prod_replicate]

theorem closed_mass_bulk (ha : Occupation a) (hc : Summable (fun h => ‖coeff a h‖)) (n : ℕ) :
    (∑' z : Fin n → d → ℤ, ColdMean.closedMass (coeff a) z) = Complex.ofReal (∫ t, a t ^ n) := by
  change ColdWalk.power (coeff a) n 0 = _
  rw [ColdMean.power_coeff ha hc]
  simp only [coeff,mFourierCoeff,neg_zero,mFourier_zero,ContinuousMap.one_apply,one_smul,
    integral_complex_ofReal]

end Lattice.WarmWalk
