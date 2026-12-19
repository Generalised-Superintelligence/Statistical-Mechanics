module

public import Lattice.LayerSlopeStrong
public import Lattice.LayerSlopeGeneral
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Matrix.Normed

/-!
# Finite operator matrices and exponential intertwining
-/

@[expose] public section
noncomputable section
open NormedSpace Filter
open scoped Matrix ComplexConjugate ComplexOrder InnerProductSpace Topology
namespace Lattice.LayerSlope

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]

def matrixOf (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ κ) : Matrix κ ι ℂ :=
  T.toLinearMap.toMatrix (EuclideanSpace.basisFun ι ℂ).toBasis (EuclideanSpace.basisFun κ ℂ).toBasis

omit [Fintype ν] [DecidableEq ν] [DecidableEq κ] in
theorem matrix_entry (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ κ) (i : κ) (j : ι) :
    matrixOf T i j = ⟪EuclideanSpace.basisFun κ ℂ i, T (EuclideanSpace.basisFun ι ℂ j)⟫_ℂ := by
  rw [matrixOf, LinearMap.toMatrix_apply]
  exact (EuclideanSpace.basisFun_inner κ ℂ _ _).symm

omit [DecidableEq ν] in
theorem matrix_comp (T : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ ν)
    (U : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ κ) :
    matrixOf (T ∘L U) = matrixOf T * matrixOf U := by
  unfold matrixOf
  rw [ContinuousLinearMap.toLinearMap_comp]
  exact LinearMap.toMatrix_comp (EuclideanSpace.basisFun ι ℂ).toBasis
    (EuclideanSpace.basisFun κ ℂ).toBasis (EuclideanSpace.basisFun ν ℂ).toBasis _ _

omit [Fintype ν] [DecidableEq ν] in
theorem matrix_adjoint (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ κ) :
    matrixOf T.adjoint = (matrixOf T)ᴴ := by
  unfold matrixOf
  rw [← ContinuousLinearMap.adjoint_toLinearMap, LinearMap.toMatrix_adjoint]

omit [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν] in
theorem matrix_one : matrixOf (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) = 1 := by
  unfold matrixOf
  exact LinearMap.toMatrix_id _

omit [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν] in
theorem matrix_sub (T U : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
    matrixOf (T-U) = matrixOf T - matrixOf U := by
  unfold matrixOf
  exact map_sub (LinearMap.toMatrix _ _) _ _

omit [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν] in
theorem matrix_positive {T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
    (hT : T.IsPositive) : (matrixOf T).PosSemidef := by
  unfold matrixOf
  exact (LinearMap.posSemidef_toMatrix_iff _).mpr hT

omit [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν] in
def matrixRingHom : (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) →+* Matrix ι ι ℂ :=
  (LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun ι ℂ).toBasis).toRingHom.comp
    ContinuousLinearMap.toLinearMapRingHom

open scoped Matrix.Norms.Operator in
omit [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν] in
theorem matrix_exp (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (z : ℂ) :
    matrixOf (exp (z • T)) = exp (z • matrixOf T) := by
  have h : Continuous (matrixRingHom (ι := ι)) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun A => matrixOf A i j)
    simp only [matrix_entry]
    fun_prop
  have he := map_exp_of_mem_ball (𝕂 := ℂ) (matrixRingHom (ι := ι)) h (z • T)
    ((expSeries_radius_eq_top ℂ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)).symm ▸ edist_lt_top _ _)
  change matrixOf (exp (z • T)) = exp (matrixOf (z • T)) at he
  rw [he]
  congr 1

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℂ E] [NormedSpace ℂ F] [CompleteSpace E] [CompleteSpace F]

theorem exponential_intertwine (A : E →L[ℂ] E) (B : F →L[ℂ] F) (L : F →L[ℂ] E)
    (h : ∀ x, A (L x) = L (B x)) (z : ℂ) (x : F) :
    exp (z • A) (L x) = L (exp (z • B) x) := by
  have hp (m : ℕ) : (A^m) (L x) = L ((B^m) x) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ']
      change A ((A^m) (L x)) = L (B ((B^m) x))
      rw [ih, h]
  have ha := (ContinuousLinearMap.apply ℂ E (L x)).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • A))
  have hb := L.hasSum ((ContinuousLinearMap.apply ℂ F x).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • B)))
  apply ha.unique
  refine hb.congr_fun fun m => ?_
  change ((m.factorial : ℂ)⁻¹ • ((z • A)^m)) (L x) = L (((m.factorial : ℂ)⁻¹ • ((z • B)^m)) x)
  simp only [smul_pow, smul_apply, map_smul, hp]

end Lattice.LayerSlope
