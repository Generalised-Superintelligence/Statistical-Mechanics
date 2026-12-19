module

public import Lattice.WarmWalkAverageGeometry
public import Lattice.WarmWalkGeometry
public import Lattice.WarmSpitzerMean

/-!
# Identifying singleton block peaks with Spitzer's partial sums
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Topology Filter
open scoped Classical BigOperators RealInnerProductSpace ENNReal Lattice.Symbol
open Continuum.Directions
open Continuum.GraphWindow (Patch)
open Continuum.GraphWeights (Partition)
open Continuum.GraphArea (area)
open Lattice.Atoms
namespace Lattice.WarmWalkAverage

theorem list_prefix {n : ℕ} (x : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) :
    (((List.finRange n).take k).map x).sum = WarmSpitzer.prefixSum x k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : k < (List.finRange n).length := by simp; omega
    rw [List.take_succ_eq_append_getElem h,List.map_append,List.sum_append,
      ih (by omega),WarmSpitzer.prefix_succ]
    simp [WarmSpitzer.value,show k < n by omega]

theorem block_prefix {n : ℕ} (x : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) :
    (((WarmWalk.blocks n).take k).map fun b => ∑ j ∈ b, x j).sum =
      WarmSpitzer.prefixSum x k := by
  rw [WarmWalk.blocks,← List.map_take,List.map_map]
  have eq : ((fun b : Finset (Fin n) => ∑ j ∈ b, x j) ∘ fun i => ({i}:Finset (Fin n))) = x := by
    funext i
    simp
  rw [eq]
  exact list_prefix x k hk

theorem singleton_peak {n : ℕ} (x : Fin n → ℝ) :
    ColdCumulant.peak x (WarmWalk.blocks n) = WarmSpitzer.peak x n := by
  rw [ColdCumulant.peak_eq_prefix]
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    have hi : i.val ≤ n := by
      have j := i.isLt
      have e := WarmWalk.blocks_length n
      omega
    rw [block_prefix x i.val hi]
    exact WarmSpitzer.prefix_le_peak x hi
  · obtain ⟨k,hk,he⟩ := WarmSpitzer.peak_attained x n
    rw [he]
    let i : Fin ((WarmWalk.blocks n).length+1) := ⟨k,by rw [WarmWalk.blocks_length]; omega⟩
    have j := Finset.le_sup' (s := (Finset.univ : Finset (Fin ((WarmWalk.blocks n).length+1))))
      (fun j => (((WarmWalk.blocks n).take j.val).map fun b => ∑ m ∈ b, x m).sum)
      (Finset.mem_univ i)
    rw [block_prefix x i.val (by simpa [i] using hk)] at j
    exact j

variable {d : Type*} [Fintype d]

theorem directional_peak {n : ℕ} (z : Fin n → (d → ℤ))
    (u : Sphere (EuclideanSpace ℝ d)) :
    MultiLoss.peak (ColdLoss.vectors z (WarmWalk.blocks n)) u =
      WarmSpitzer.peak (fun i => ColdLoss.projection u (z i)) n := by
  rw [ColdLoss.peak_eq,singleton_peak]

theorem directional_prefix {n k : ℕ} (hk : k ≤ n) (z : Fin n → (d → ℤ))
    (u : Sphere (EuclideanSpace ℝ d)) :
    WarmSpitzer.prefixSum (fun i => ColdLoss.projection u (z i)) k =
      inner ℝ (u:EuclideanSpace ℝ d) (vec (partialSum z k)) := by
  rw [WarmSpitzer.prefix_eq _ hk]
  change _ = ColdLoss.projection u (partialSum z k)
  rw [partialSum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

end Lattice.WarmWalkAverage
