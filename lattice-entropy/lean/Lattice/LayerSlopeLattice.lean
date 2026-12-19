module

public import Lattice.LayerSlopeMatrices
public import Lattice.SiteMaskFinite
public import Lattice.SiteMaskLimit

/-!
# Infinite lattice compressions

Finite support projections converge strongly to the identity. The
associated compressed matrices have Gram matrices tending to one.
This passes the finite Pick property to arbitrary fixed finite-rank
isometric compressions of bounded positive lattice contractions.
-/

@[expose] public section
noncomputable section
open NormedSpace Filter
open scoped Matrix ComplexConjugate ComplexOrder InnerProductSpace Topology lp Classical
namespace Lattice.LayerSlope

open Lattice.SiteMask

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

abbrev Op (ι : Type*) := Space ι →L[ℂ] Space ι
abbrev Embed (ι κ : Type*) [Fintype κ] := EuclideanSpace ℂ κ →L[ℂ] Space ι

def truncation (G : Op ι) (S : Finset ι) : Op ι := mask (S : Set ι) * G * mask (S : Set ι)

def finiteOperator (G : Op ι) (S : Finset ι) : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S :=
  (embed S).toContinuousLinearMap.adjoint ∘L G ∘L (embed S).toContinuousLinearMap

def finiteEmbedding (V : Embed ι κ) (S : Finset ι) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ S :=
  (embed S).toContinuousLinearMap.adjoint ∘L V

def latticeCompression (G : Op ι) (V : Embed ι κ) : Matrix κ κ ℂ :=
  matrixOf (V.adjoint ∘L G ∘L V)

omit [Fintype κ] [DecidableEq κ] in
theorem mask_limit (x : Space ι) : Tendsto (fun S : Finset ι => mask (S : Set ι) x) atTop (𝓝 x) := by
  have h := tendsto_mask (fun S : Finset ι => (S : Set ι)) Set.univ atTop (fun i => by
    filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with S hS
    simpa using Finset.singleton_subset_iff.mp hS) x
  simpa using h

omit [Fintype κ] [DecidableEq κ] in
theorem truncation_bound (G : Op ι) (hG : ‖G‖ ≤ 1) (S : Finset ι) : ‖truncation G S‖ ≤ 1 := by
  have hp := norm_mask_le (S : Set ι)
  have h := (norm_mul_le (mask (S : Set ι)) G).trans
    (by simpa using mul_le_mul hp hG (norm_nonneg _) zero_le_one)
  exact (norm_mul_le _ _).trans (by simpa using mul_le_mul h hp (norm_nonneg _) zero_le_one)

omit [Fintype κ] [DecidableEq κ] in
theorem truncation_limit (G : Op ι) (hG : ‖G‖ ≤ 1) (x : Space ι) :
    Tendsto (fun S : Finset ι => truncation G S x) atTop (𝓝 (G x)) := by
  have h := apply_strong_limit (mask_limit x)
    (A := fun _ : Finset ι => G) (B := G) (fun _ => tendsto_const_nhds) (fun _ => hG)
  have h' := apply_strong_limit h (A := fun S : Finset ι => mask (S : Set ι)) (B := 1)
    (fun x => by simpa using mask_limit x) (fun S => norm_mask_le (S : Set ι))
  exact h'

omit [Fintype κ] [DecidableEq κ] in
theorem truncation_intertwine (G : Op ι) (S : Finset ι) (x : EuclideanSpace ℂ S) :
    truncation G S (embed S x) = embed S (finiteOperator G S x) := by
  have h : mask (S : Set ι) (embed S x) = embed S x := by
    rw [← range_projection, ContinuousLinearMap.comp_apply]
    change embed S ((embed S).toContinuousLinearMap.adjoint (embed S x)) = _
    have h' := DFunLike.congr_fun (adjoint_embed S) x
    exact congrArg (embed S) h'
  change mask (S : Set ι) (G (mask (S : Set ι) (embed S x))) = _
  rw [h, ← range_projection]
  rfl

omit [Fintype κ] [DecidableEq κ] in
theorem truncation_exponential_intertwine (G : Op ι) (S : Finset ι) (z : ℂ) (x : EuclideanSpace ℂ S) :
    exp (z • truncation G S) (embed S x) = embed S (exp (z • finiteOperator G S) x) :=
  exponential_intertwine _ _ (embed S).toContinuousLinearMap (truncation_intertwine G S) z x

omit [Fintype κ] [DecidableEq κ] in
theorem finiteOperator_positive (G : Op ι) (hG : G.IsPositive) (S : Finset ι) :
    (matrixOf (finiteOperator G S)).PosSemidef :=
  matrix_positive (hG.adjoint_conj (embed S).toContinuousLinearMap)

omit [Fintype κ] [DecidableEq κ] in
theorem finiteOperator_complement (G : Op ι) (hG : (1-G).IsPositive) (S : Finset ι) :
    (1 - matrixOf (finiteOperator G S)).PosSemidef := by
  have he : finiteOperator (1-G) S = 1 - finiteOperator G S := by
    ext x i
    simp only [finiteOperator, ContinuousLinearMap.comp_apply, sub_apply,
      map_sub, one_apply_eq_self]
    exact congrArg (fun y : EuclideanSpace ℂ S => y i - ((embed S).toContinuousLinearMap.adjoint
      (G ((embed S).toContinuousLinearMap x))) i) (DFunLike.congr_fun (adjoint_embed S) x)
  have h := finiteOperator_positive (1-G) hG S
  rw [he, matrix_sub, matrix_one] at h
  exact h

omit [DecidableEq κ] in
theorem lift_finiteEmbedding (V : Embed ι κ) (S : Finset ι) (x : EuclideanSpace ℂ κ) :
    embed S (finiteEmbedding V S x) = mask (S : Set ι) (V x) := by
  rw [← range_projection]
  rfl

theorem finite_exponential_entry (G : Op ι) (V : Embed ι κ) (z : ℂ) (S : Finset ι) (i j : κ) :
    exponentialCompression (matrixOf (finiteOperator G S)) (matrixOf (finiteEmbedding V S)) z i j =
      ⟪mask (S : Set ι) (V (EuclideanSpace.basisFun κ ℂ i)),
        exp (z • truncation G S) (mask (S : Set ι) (V (EuclideanSpace.basisFun κ ℂ j)))⟫_ℂ := by
  rw [exponentialCompression, ← matrix_exp, ← matrix_adjoint, ← matrix_comp, ← matrix_comp, matrix_entry]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  rw [← (embed S).inner_map_map, ← truncation_exponential_intertwine G S,
    lift_finiteEmbedding, lift_finiteEmbedding]

theorem finite_derivative_entry (G : Op ι) (V : Embed ι κ) (z : ℂ) (S : Finset ι) (i j : κ) :
    derivativeCompression (matrixOf (finiteOperator G S)) (matrixOf (finiteEmbedding V S)) z i j =
      ⟪mask (S : Set ι) (V (EuclideanSpace.basisFun κ ℂ i)),
        (truncation G S * exp (z • truncation G S))
          (mask (S : Set ι) (V (EuclideanSpace.basisFun κ ℂ j)))⟫_ℂ := by
  rw [derivativeCompression, ← matrix_exp, ← matrix_adjoint, ← matrix_comp, ← matrix_comp, ← matrix_comp, matrix_entry]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  rw [← (embed S).inner_map_map, ← truncation_intertwine G S,
    ← truncation_exponential_intertwine G S,
    lift_finiteEmbedding, lift_finiteEmbedding]
  rfl

theorem lattice_entry (G : Op ι) (V : Embed ι κ) (i j : κ) :
    latticeCompression G V i j = ⟪V (EuclideanSpace.basisFun κ ℂ i), G (V (EuclideanSpace.basisFun κ ℂ j))⟫_ℂ := by
  rw [latticeCompression, matrix_entry]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

theorem gram_limit (V : Embed ι κ) (hV : V.adjoint ∘L V = 1) :
    Tendsto (fun S : Finset ι => (matrixOf (finiteEmbedding V S))ᴴ * matrixOf (finiteEmbedding V S)) atTop
      (𝓝 (1 : Matrix κ κ ℂ)) := by
  apply tendsto_pi_nhds.mpr; intro i
  apply tendsto_pi_nhds.mpr; intro j
  have he (S : Finset ι) : ((matrixOf (finiteEmbedding V S))ᴴ * matrixOf (finiteEmbedding V S)) i j =
      ⟪mask (S : Set ι) (V (EuclideanSpace.basisFun κ ℂ i)),
        mask (S : Set ι) (V (EuclideanSpace.basisFun κ ℂ j))⟫_ℂ := by
    rw [← matrix_adjoint, ← matrix_comp, matrix_entry]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    rw [← (embed S).inner_map_map, lift_finiteEmbedding, lift_finiteEmbedding]
  have he' : (1 : Matrix κ κ ℂ) i j = ⟪V (EuclideanSpace.basisFun κ ℂ i), V (EuclideanSpace.basisFun κ ℂ j)⟫_ℂ := by
    rw [← matrix_one, ← hV, matrix_entry, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  simp only [he, he']
  exact (mask_limit _).inner (mask_limit _)

theorem lattice_exponential_limit (G : Op ι) (hg : ‖G‖ ≤ 1) (V : Embed ι κ) (z : ℂ) :
    Tendsto (fun S : Finset ι => exponentialCompression (matrixOf (finiteOperator G S))
      (matrixOf (finiteEmbedding V S)) z) atTop (𝓝 (latticeCompression (exp (z • G)) V)) := by
  apply tendsto_pi_nhds.mpr; intro i
  apply tendsto_pi_nhds.mpr; intro j
  simp only [finite_exponential_entry, lattice_entry]
  apply (mask_limit _).inner
  exact apply_uniform_limit (mask_limit _) (strong_exp_limit (truncation_limit G hg) (truncation_bound G hg) z)
    (Real.exp ‖z‖) (Real.exp_pos _).le (fun S => exponential_norm_bound _ (truncation_bound G hg S) z)

theorem lattice_derivative_limit (G : Op ι) (hg : ‖G‖ ≤ 1) (V : Embed ι κ) (z : ℂ) :
    Tendsto (fun S : Finset ι => derivativeCompression (matrixOf (finiteOperator G S))
      (matrixOf (finiteEmbedding V S)) z) atTop (𝓝 (latticeCompression (G * exp (z • G)) V)) := by
  apply tendsto_pi_nhds.mpr; intro i
  apply tendsto_pi_nhds.mpr; intro j
  simp only [finite_derivative_entry, lattice_entry]
  apply (mask_limit _).inner
  exact apply_uniform_limit (mask_limit _) (strong_derivative_limit (truncation_limit G hg) (truncation_bound G hg) z)
    (Real.exp ‖z‖) (Real.exp_pos _).le (fun S => derivative_norm_bound _ (truncation_bound G hg S) z)

theorem lattice_sector_bound (G : Op ι) (hG : G.IsPositive) (hC : (1-G).IsPositive) (hg : ‖G‖ ≤ 1)
    (V : Embed ι κ) (hV : V.adjoint ∘L V = 1) (z : ℂ) (hz : |z.im| < Real.pi) (x : κ → ℂ) :
    sectorMargin z * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ κ)‖ ^ 2 ≤
      (rotation z * (star x ⬝ᵥ (latticeCompression (exp (z • G)) V *ᵥ x))).re := by
  have hv := (quadratic_real_limit (gram_limit V hV) x).const_mul (sectorMargin z)
  rw [Matrix.one_mulVec, quadratic_norm] at hv
  exact le_of_tendsto_of_tendsto hv (quadratic_limit (lattice_exponential_limit G hg V z) z x)
    (Eventually.of_forall fun S => gram_sector_bound _ (finiteOperator_positive G hG S)
      (finiteOperator_complement G hC S) _ z hz x)

theorem lattice_strip_unit_det (G : Op ι) (hG : G.IsPositive) (hC : (1-G).IsPositive) (hg : ‖G‖ ≤ 1)
    (V : Embed ι κ) (hV : V.adjoint ∘L V = 1) (z : ℂ) (hz : |z.im| < Real.pi) :
    IsUnit (latticeCompression (exp (z • G)) V).det :=
  unit_det_of_sector _ z hz (lattice_sector_bound G hG hC hg V hV z hz)

theorem lattice_pick (G : Op ι) (hG : G.IsPositive) (hC : (1-G).IsPositive) (hg : ‖G‖ ≤ 1)
    (V : Embed ι κ) (hV : V.adjoint ∘L V = 1) (z : ℂ) (hz : |z.im| < Real.pi) (ht : 0 ≤ z.im) :
    IsUnit (latticeCompression (exp (z • G)) V).det ∧
      0 ≤ (Matrix.trace ((latticeCompression (exp (z • G)) V)⁻¹ *
        latticeCompression (G * exp (z • G)) V)).im :=
  gram_compression_limit _ _ (finiteOperator_positive G hG) (finiteOperator_complement G hC)
    (gram_limit V hV) z hz ht (lattice_exponential_limit G hg V z) (lattice_derivative_limit G hg V z)

end Lattice.LayerSlope
