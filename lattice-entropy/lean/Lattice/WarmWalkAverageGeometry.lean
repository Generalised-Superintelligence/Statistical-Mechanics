module

public import Lattice.WarmWalkAverageSymmetry
public import Lattice.ColdVariance
public import Lattice.ColdLossGeometry

/-!
# Integrable geometric observables of a lattice walk
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Topology Filter
open scoped Classical BigOperators RealInnerProductSpace ENNReal Lattice.Symbol
open Continuum.BlockRotation Continuum.Directions
open Continuum.GraphWindow (Patch)
open Continuum.GraphWeights (Partition)
open Continuum.GraphArea (area)
open Lattice.Atoms
namespace Lattice.WarmWalkAverage

variable {ι d : Type*} [Fintype d] [Fintype ι]

def lengthSum (z : ι → (d → ℤ)) : ℝ := ∑ i, ‖vec (z i)‖

theorem lengthSum_nonneg (z : ι → (d → ℤ)) : 0 ≤ lengthSum z := by
  unfold lengthSum
  positivity

theorem peak_le (z : ι → (d → ℤ)) (l : List (Finset ι))
    (hl : l ∈ partitions (Finset.univ : Finset ι)) (u : Sphere (EuclideanSpace ℝ d)) :
    |MultiLoss.peak (ColdLoss.vectors z l) u| ≤ lengthSum z := by
  unfold MultiLoss.peak
  rw [abs_of_nonneg (MultiLoss.maximum_nonneg _ _)]
  exact MultiLoss.maximum_le _ _ (lengthSum_nonneg z) fun v hv =>
    (le_abs_self _).trans ((Continuum.Directions.projection u v).trans (ColdLoss.vector_norm z l hl hv))

theorem peak_integrable (z : ι → (d → ℤ)) (l : List (Finset ι))
    (hl : l ∈ partitions (Finset.univ : Finset ι)) (σ : Measure (Sphere (EuclideanSpace ℝ d)))
    [IsFiniteMeasure σ] : Integrable (MultiLoss.peak (ColdLoss.vectors z l)) σ :=
  Continuum.Cosine.bounded (MultiLoss.peak_continuous _).measurable (peak_le z l hl)

theorem peak_integral_le (z : ι → (d → ℤ)) (l : List (Finset ι))
    (hl : l ∈ partitions (Finset.univ : Finset ι)) (σ : Measure (Sphere (EuclideanSpace ℝ d)))
    [IsFiniteMeasure σ] :
    |∫ u, MultiLoss.peak (ColdLoss.vectors z l) u ∂σ| ≤ σ.real univ *lengthSum z := by
  rw [← Real.norm_eq_abs,mul_comm]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun u => by
    rw [Real.norm_eq_abs]; exact peak_le z l hl u)

def partialSum {n : ℕ} (z : Fin n → (d → ℤ)) (k : ℕ) : d → ℤ :=
  ∑ i, if i.val<k then z i else 0

theorem partial_norm_le {n : ℕ} (z : Fin n → (d → ℤ)) (k : ℕ) :
    ‖vec (partialSum z k)‖ ≤ lengthSum z := by
  change ‖ColdLoss.vecMap d (partialSum z k)‖ ≤ lengthSum z
  rw [partialSum,map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  split
  · rfl
  · rw [map_zero,norm_zero]
    exact norm_nonneg _

theorem width_le {n : ℕ} (z : Fin n → (d → ℤ)) (k : ℕ)
    (σ : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure σ] :
    |width σ (vec (partialSum z k))| ≤ σ.real univ *lengthSum z := by
  rw [width,← Real.norm_eq_abs,mul_comm]
  refine norm_integral_le_of_norm_le_const (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs,abs_abs]
  exact (Continuum.Directions.projection u _).trans (partial_norm_le z k)

theorem peak_summable {c : (d → ℤ) → ℂ}
    (hc : Summable (fun h => (1+‖vec h‖)*‖c h‖))
    (l : List (Finset ι)) (hl : l ∈ partitions (Finset.univ : Finset ι))
    (σ : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure σ] :
    Summable (fun z : ι → (d → ℤ) =>
      closedWeight c z * (↑(∫ u, MultiLoss.peak (ColdLoss.vectors z l) u ∂σ):ℂ)) := by
  refine weighted_summable (fun h => norm_nonneg (vec h)) hc (K := σ.real univ) measureReal_nonneg (fun z => ?_)
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact peak_integral_le z l hl σ

theorem width_summable {c : (d → ℤ) → ℂ}
    (hc : Summable (fun h => (1+‖vec h‖)*‖c h‖))
    (n k : ℕ) (σ : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure σ] :
    Summable (fun z : Fin n → (d → ℤ) =>
      closedWeight c z * (↑(width σ (vec (partialSum z k))):ℂ)) := by
  refine weighted_summable (fun h => norm_nonneg (vec h)) hc (K := σ.real univ) measureReal_nonneg (fun z => ?_)
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact width_le z k σ

end Lattice.WarmWalkAverage
