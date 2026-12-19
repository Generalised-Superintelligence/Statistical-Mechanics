module

public import Lattice.SiteTrace
public import Continuum.EntropyBudget
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# Entropy continuity of finite compressions

A finite column decomposition supplies a rank-one cost for a matrix
perturbation. This allows the entropy modulus from the spectral-shift
estimate to be used without matching eigenvectors or prescribing an
ordering of the eigenvalues.
-/

@[expose] public section
noncomputable section
open Set Matrix ContinuousLinearMap InnerProductSpace
open scoped Classical InnerProductSpace ComplexConjugate
namespace Lattice.FlowRelative

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Space (ι : Type*) := EuclideanSpace ℂ ι

def op (A : Matrix ι ι ℂ) : Space ι →L[ℂ] Space ι :=
  A.toEuclideanLin.toContinuousLinearMap

theorem op_sub (A B : Matrix ι ι ℂ) : op (A-B) = op A-op B := by
  apply ContinuousLinearMap.ext
  intro x
  change (A-B).toEuclideanLin x = A.toEuclideanLin x-B.toEuclideanLin x
  rw [map_sub,LinearMap.sub_apply]

theorem op_eigen (A : Matrix ι ι ℂ) (h : A.IsHermitian) (i : ι) :
    op A (h.eigenvectorBasis i) = (h.eigenvalues i:ℂ) • h.eigenvectorBasis i := by
  change A.toEuclideanLin (h.eigenvectorBasis i) = _
  rw [Matrix.toLpLin_apply]
  change WithLp.toLp 2 (A *ᵥ ⇑(h.eigenvectorBasis i)) = _
  rw [h.mulVec_eigenvectorBasis,WithLp.toLp_smul,WithLp.toLp_ofLp,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

theorem represents (A : Matrix ι ι ℂ) (h : A.IsHermitian)
    (bounds : ∀ i, h.eigenvalues i ∈ Icc (0:ℝ) 1) :
    Continuum.CutTrace.Represents (op A) (fun f => ∑ i, f (h.eigenvalues i)) := by
  let s : Continuum.PositiveTrace.Spectrum (op A) :=
    { I := ι
      basis := h.eigenvectorBasis.toHilbertBasis
      level := h.eigenvalues
      positive := fun i => (bounds i).1
      finite := Summable.of_finite
      eigen := fun i => by
        rw [OrthonormalBasis.coe_toHilbertBasis]
        exact op_eigen A h i
      compact := isCompactOperator_of_locallyCompactSpace_dom (op A)
      symm := Matrix.isSymmetric_toEuclideanLin_iff.mpr h }
  refine ⟨s,⟨fun i => (bounds i).2,fun _ _ => Summable.of_finite⟩,?_⟩
  intro f _
  exact tsum_fintype _

theorem op_column (A : Matrix ι ι ℂ) (i : ι) :
    op A (EuclideanSpace.basisFun ι ℂ i) =
      ∑ j, A j i • EuclideanSpace.basisFun ι ℂ j := by
  apply WithLp.ofLp_injective
  funext k
  simp [op,Matrix.toLpLin_apply,EuclideanSpace.basisFun_apply,EuclideanSpace.single,
    Finset.sum_apply,Pi.smul_apply,Pi.single_apply,mul_ite]

theorem op_column_bound (A : Matrix ι ι ℂ) {r : ℝ}
    (h : ∀ i j, ‖A i j‖ ≤ r) (i : ι) :
    ‖op A (EuclideanSpace.basisFun ι ℂ i)‖ ≤ (Fintype.card ι:ℝ)*r := by
  rw [op_column]
  refine (norm_sum_le ..).trans ?_
  simp only [norm_smul,(EuclideanSpace.basisFun ι ℂ).orthonormal.norm_eq_one,mul_one]
  exact (Finset.sum_le_sum fun j _ => h j i).trans_eq (by simp)

omit [DecidableEq ι] in
theorem column_cost (D : Space ι →L[ℂ] Space ι) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, ‖D (EuclideanSpace.basisFun ι ℂ i)‖ ≤ B) (q : ℝ) :
    Continuum.RankBound.Cost D q ((Fintype.card ι:ℝ)*B^q) := by
  let b := EuclideanSpace.basisFun ι ℂ
  let x := fun i => ((B:ℂ)⁻¹) • D (b i)
  have hx (i : ι) : (B:ℂ) • x i = D (b i) := by
    by_cases h0 : B = 0
    · have hD : D (b i) = 0 := norm_le_zero_iff.mp (h0 ▸ h i)
      simp [h0,hD]
    · dsimp only [x]
      rw [smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h0),one_smul]
  refine ⟨ι,fun _ => B,x,b,⟨fun _ => hB,?_,fun i => (b.orthonormal.norm_eq_one i).le,
    Summable.of_finite,?_⟩,Summable.of_finite,?_⟩
  · intro i
    by_cases h0 : B = 0
    · simp [x,h0]
    · dsimp only [x]
      rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hB,
        inv_mul_le_iff₀ (lt_of_le_of_ne hB (Ne.symm h0)),mul_one]
      exact h i
  · have hsum : (∑ i, (B:ℂ) • rankOne ℂ (x i) (b i)) = D := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [sum_apply,smul_apply,rankOne_apply]
      calc
        _ = ∑ i, ⟪b i,v⟫_ℂ • D (b i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [smul_comm,hx]
        _ = D (∑ i, ⟪b i,v⟫_ℂ • b i) := by simp only [map_sum,map_smul]
        _ = D v := by simp only [← OrthonormalBasis.repr_apply_apply,b.sum_repr]
    rw [← hsum]
    exact hasSum_fintype _
  · rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

#print axioms column_cost

theorem matrix_bound {α q K : ℝ} (hα : 0 < α) (hq : q ∈ Ioo (0:ℝ) 1)
    (control : Continuum.EntropyBudget.Controlled α q K)
    (A B : Matrix ι ι ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (a : ∀ i, hA.eigenvalues i ∈ Icc (0:ℝ) 1)
    (b : ∀ i, hB.eigenvalues i ∈ Icc (0:ℝ) 1)
    {r : ℝ} (hr : 0 ≤ r) (he : ∀ i j, ‖A i j-B i j‖ ≤ r) :
    |(∑ i, Continuum.Renyi.entropy α (hA.eigenvalues i)) -
      (∑ i, Continuum.Renyi.entropy α (hB.eigenvalues i))| ≤
      K*((Fintype.card ι:ℝ)*((Fintype.card ι:ℝ)*r)^q) := by
  have hc : Continuum.RankBound.Cost (op A-op B) q
      ((Fintype.card ι:ℝ)*((Fintype.card ι:ℝ)*r)^q) := by
    rw [← op_sub]
    exact column_cost _ (by positivity) (op_column_bound _ (fun i j => he i j)) _
  exact Continuum.EntropyBudget.bound hα hq control (represents A hA a)
    (represents B hB b) hc

#print axioms matrix_bound

end Lattice.FlowRelative
