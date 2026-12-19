module

public import Lattice.WarmWalkAveragePeak

/-!
# Integrating the closed-walk Spitzer identity against the boundary area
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

variable {d : Type*} [Fintype d]
variable {U : Set (EuclideanSpace ℝ d)} {S : Finset (Patch U)}

theorem half_width (A : Partition S) (v : EuclideanSpace ℝ d) :
    width (ColdVariance.halfArea A) v = width (area A) v / 2 := by
  rw [width,width,ColdVariance.halfArea,integral_smul_measure]
  simp [div_eq_mul_inv,mul_comm]

theorem pointwise_peak {n : ℕ} (z : Fin n → (d → ℤ))
    (hz : ∑ i, z i = 0) (u : Sphere (EuclideanSpace ℝ d)) :
    (∑ σ : Equiv.Perm (Fin n),
      MultiLoss.peak (ColdLoss.vectors (permute σ z) (WarmWalk.blocks n)) u) =
        ∑ k ∈ Finset.Ico 1 n, (k:ℝ)⁻¹ *
          (∑ σ : Equiv.Perm (Fin n),
            |inner ℝ (u:EuclideanSpace ℝ d) (vec (partialSum (permute σ z) k))|) / 2 := by
  let f : Fin n → ℝ := fun i => ColdLoss.projection u (z i)
  have fzero : ∑ i, f i = 0 := by
    change (∑ i, ColdLoss.projection u (z i)) = 0
    rw [← map_sum,hz,map_zero]
  calc
    _ = ∑ σ : Equiv.Perm (Fin n), WarmSpitzer.peak (f ∘ σ) n := by
      apply Finset.sum_congr rfl
      intro σ _
      exact directional_peak (permute σ z) u
    _ = _ := by
      rw [WarmSpitzer.closed_walk f fzero]
      apply Finset.sum_congr rfl
      intro k hk
      apply congrArg (fun x : ℝ => (k:ℝ)⁻¹*x/2)
      apply Finset.sum_congr rfl
      intro σ _
      change |WarmSpitzer.prefixSum (fun i => ColdLoss.projection u (permute σ z i)) k| = _
      rw [directional_prefix (Finset.mem_Ico.mp hk).2.le]

theorem integrate_sums {X I : Type*} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) (K : Finset ℕ) (F : I → X → ℝ) (G : ℕ → I → X → ℝ)
    (Fi : ∀ i, Integrable (F i) μ) (Gi : ∀ k i, Integrable (G k i) μ)
    (pointwise : ∀ x, (∑ i, F i x) = ∑ k ∈ K, (k:ℝ)⁻¹ * (∑ i, G k i x)/2) :
    (∑ i, ∫ x, F i x ∂μ) = ∑ k ∈ K, (k:ℝ)⁻¹ * (∑ i, ∫ x, G k i x ∂μ)/2 := by
  let H : ℕ → X → ℝ := fun k x => (k:ℝ)⁻¹ * (∑ i, G k i x)/2
  have Hi (k : ℕ) : Integrable (H k) μ :=
    ((integrable_finsetSum Finset.univ (fun i _ => Gi k i)).const_mul _).div_const _
  calc
    _ = ∫ x, ∑ i, F i x ∂μ := (integral_finsetSum Finset.univ (fun i _ => Fi i)).symm
    _ = ∫ x, ∑ k ∈ K, H k x ∂μ := integral_congr_ae (ae_of_all _ pointwise)
    _ = ∑ k ∈ K, ∫ x, H k x ∂μ := integral_finsetSum _ (fun k _ => Hi k)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      unfold H
      rw [integral_div,integral_const_mul,integral_finsetSum _ (fun i _ => Gi k i)]

/-- Integration of the permutation-summed endpoint formula. -/
theorem integrated_peak {n : ℕ} (A : Partition S) (z : Fin n → (d → ℤ))
    (hz : ∑ i, z i = 0) :
    (∑ σ : Equiv.Perm (Fin n), ∫ u,
      MultiLoss.peak (ColdLoss.vectors (permute σ z) (WarmWalk.blocks n)) u ∂area A) =
        ∑ k ∈ Finset.Ico 1 n, (k:ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin n),
            width (ColdVariance.halfArea A) (vec (partialSum (permute σ z) k)) := by
  let F : Equiv.Perm (Fin n) → Sphere (EuclideanSpace ℝ d) → ℝ := fun σ u =>
    MultiLoss.peak (ColdLoss.vectors (permute σ z) (WarmWalk.blocks n)) u
  let G : ℕ → Equiv.Perm (Fin n) → Sphere (EuclideanSpace ℝ d) → ℝ := fun k σ u =>
    |inner ℝ (u:EuclideanSpace ℝ d) (vec (partialSum (permute σ z) k))|
  let _ : IsFiniteMeasure (area A) := Continuum.GraphArea.area_finite A
  have Fi (σ : Equiv.Perm (Fin n)) : Integrable (F σ) (area A) := by
    change Integrable (MultiLoss.peak (ColdLoss.vectors (permute σ z) (WarmWalk.blocks n))) (area A)
    have hcont := MultiLoss.peak_continuous (ColdLoss.vectors (permute σ z) (WarmWalk.blocks n))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have Gi (k : ℕ) (σ : Equiv.Perm (Fin n)) : Integrable (G k σ) (area A) :=
    finite_width (area A) (vec (partialSum (permute σ z) k))
  have h := integrate_sums (area A) (Finset.Ico 1 n) F G Fi Gi (pointwise_peak z hz)
  change (∑ σ : Equiv.Perm (Fin n), ∫ u, F σ u ∂area A) = _
  rw [h]
  apply Finset.sum_congr rfl
  intro k _
  have e : (∑ σ : Equiv.Perm (Fin n),
      width (ColdVariance.halfArea A) (vec (partialSum (permute σ z) k))) =
      (∑ σ : Equiv.Perm (Fin n), ∫ u, G k σ u ∂area A)/2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro σ _
    exact half_width A _
  rw [e,mul_div_assoc]

end Lattice.WarmWalkAverage
