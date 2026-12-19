module

public import Lattice.WarmJensen
public import Lattice.WarmFinite

@[expose] public section
noncomputable section

open MeasureTheory Set UnitAddTorus ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate InnerProductSpace lp
open Lattice.Symbol Lattice.WarmJensen Lattice.SiteMask
open Lattice.SitePower (FiniteSpace lift lower compression)
namespace Lattice.WarmSplitJensen

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

def image (ha : Occupation a) (S : Finset (d → ℤ)) (i : S) : Space (d → ℤ) :=
  lift S (eigBasis ha S i)

def weight (ha : Occupation a) (S U : Finset (d → ℤ)) (i : S) (j : U) : ℝ :=
  ‖⟪image ha U j, image ha S i⟫_ℂ‖^2

theorem weight_nonneg (ha : Occupation a) (S U : Finset (d → ℤ)) (i : S) (j : U) :
    0 ≤ weight ha S U i j := sq_nonneg _

theorem eigen_action (ha : Occupation a) (U : Finset (d → ℤ)) (j : U) :
    compression (LatticeFourier.op ha) U (eigBasis ha U j) =
      (level ha U j : ℂ) • eigBasis ha U j :=
  WarmFinite.occupation_eigen_action ha U j

theorem extend_restrict_subset {S U : Finset (d → ℤ)} (h : S ⊆ U) (x : FiniteSpace S) :
    lift U (lower U (lift S x)) = lift S x := by
  have e := DFunLike.congr_fun (range_projection U) (lift S x)
  change lift U (lower U (lift S x)) = mask (U : Set (d → ℤ)) (lift S x) at e
  rw [e]
  ext i
  change mask (U : Set (d → ℤ)) (embed S x) i = embed S x i
  rw [mask_apply, embed_apply]
  by_cases hi : i ∈ S
  · simp [hi, h hi]
  · simp [hi]

theorem row_weight_sum (ha : Occupation a) {S U : Finset (d → ℤ)} (h : S ⊆ U) (i : S) :
    (∑ j : U, weight ha S U i j) = 1 := by
  have hN : ‖lower U (image ha S i)‖ = 1 := by
    calc
      _ = ‖lift U (lower U (image ha S i))‖ := ((embed U).norm_map _).symm
      _ = ‖image ha S i‖ := by rw [image, extend_restrict_subset h]
      _ = 1 := by
        unfold image
        rw [show ‖lift S (eigBasis ha S i)‖ = ‖eigBasis ha S i‖ from (embed S).norm_map _,
          (eigBasis ha S).orthonormal.norm_eq_one]
  unfold weight
  simp_rw [show ∀ j : U, ⟪image ha U j, image ha S i⟫_ℂ =
      ⟪eigBasis ha U j, lower U (image ha S i)⟫_ℂ from
      fun j => (adjoint_inner_right (lift U) _ _).symm]
  rw [(eigBasis ha U).sum_sq_norm_inner_right, hN, one_pow]

theorem column_weight_sum (ha : Occupation a) (S U : Finset (d → ℤ)) (j : U) :
    (∑ i : S, weight ha S U i j) = ‖lower S (image ha U j)‖^2 := by
  unfold weight
  have he (i : S) : ‖⟪image ha U j, image ha S i⟫_ℂ‖ =
      ‖⟪eigBasis ha S i, lower S (image ha U j)⟫_ℂ‖ := by
    rw [norm_inner_symm (image ha U j) (image ha S i)]
    exact congrArg norm (adjoint_inner_right (lift S) _ _).symm
  simp_rw [he]
  exact (eigBasis ha S).sum_sq_norm_inner_right _

omit [Fintype d] in
theorem norm_restrict (S : Finset (d → ℤ)) (x : Space (d → ℤ)) :
    ‖lower S x‖^2 = ∑ i ∈ S, ‖x i‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_coe_sort S (fun i => ‖x i‖^2)]
  apply Finset.sum_congr rfl
  intro i _
  rw [adjoint_apply]

theorem split_column_weight_sum (ha : Occupation a) (E U : Finset (d → ℤ)) (h : E ⊆ U) (j : U) :
    (∑ i : E, weight ha E U i j) +
      (∑ i : (U \ E : Finset (d → ℤ)), weight ha (U \ E) U i j) = 1 := by
  rw [column_weight_sum, column_weight_sum, norm_restrict, norm_restrict,
    add_comm, Finset.sum_sdiff h, ← norm_restrict]
  have e : lower U (image ha U j) = eigBasis ha U j := by
    exact DFunLike.congr_fun (adjoint_embed U) _
  rw [e, (eigBasis ha U).orthonormal.norm_eq_one, one_pow]

theorem spectral_form (ha : Occupation a) (U : Finset (d → ℤ)) (x : FiniteSpace U) :
    (⟪x, compression (LatticeFourier.op ha) U x⟫_ℂ).re =
      ∑ j : U, level ha U j * ‖⟪eigBasis ha U j, x⟫_ℂ‖^2 := by
  let C := compression (LatticeFourier.op ha) U
  let b := eigBasis ha U
  have e : C x = ∑ j : U, ⟪b j, x⟫_ℂ • ((level ha U j : ℂ) • b j) := by
    calc
      _ = C (∑ j : U, (b.repr x).ofLp j • b j) := congrArg C (b.sum_repr x).symm
      _ = _ := by
        simp only [map_sum,map_smul,OrthonormalBasis.repr_apply_apply,b,C,eigen_action]
  change (⟪x, C x⟫_ℂ).re = _
  rw [e, inner_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_smul_right, inner_smul_right, ← inner_conj_symm x (b j)]
  change (⟪b j, x⟫_ℂ * ((level ha U j : ℂ) * conj ⟪b j, x⟫_ℂ)).re = _
  rw [show ⟪b j, x⟫_ℂ * ((level ha U j : ℂ) * conj ⟪b j, x⟫_ℂ) =
      (level ha U j : ℂ) * (⟪b j, x⟫_ℂ * conj ⟪b j, x⟫_ℂ) by ring,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp [Complex.mul_re, -Complex.ofReal_pow,b]

def form (ha : Occupation a) (x : Space (d → ℤ)) : ℝ :=
  (⟪x, LatticeFourier.op ha x⟫_ℂ).re

theorem compression_form (ha : Occupation a) (S : Finset (d → ℤ)) (x : FiniteSpace S) :
    (⟪x, compression (LatticeFourier.op ha) S x⟫_ℂ).re = form ha (lift S x) := by
  unfold form
  change (⟪x, lower S (LatticeFourier.op ha (lift S x))⟫_ℂ).re = _
  rw [adjoint_inner_right]

theorem eigen_form (ha : Occupation a) (S : Finset (d → ℤ)) (i : S) :
    form ha (image ha S i) = level ha S i := by
  rw [image, ← compression_form, eigen_action, inner_smul_right,
    inner_self_eq_norm_sq_to_K, (eigBasis ha S).orthonormal.norm_eq_one]
  norm_num

theorem row_weight_mean (ha : Occupation a) {S U : Finset (d → ℤ)} (h : S ⊆ U) (i : S) :
    (∑ j : U, level ha U j * weight ha S U i j) = level ha S i := by
  unfold weight
  simp_rw [show ∀ j : U, ⟪image ha U j, image ha S i⟫_ℂ =
      ⟪eigBasis ha U j, lower U (image ha S i)⟫_ℂ from
      fun j => (adjoint_inner_right (lift U) _ _).symm]
  rw [← spectral_form, compression_form, image, extend_restrict_subset h, ← image, eigen_form]

end Lattice.WarmSplitJensen
