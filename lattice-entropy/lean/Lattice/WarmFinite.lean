module

public import Lattice.WarmFiniteCore
public import Lattice.WarmCutCenter
public import Lattice.TraceLimitPolynomial
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Centered occupation traces on finite windows

The occupation eigenvectors also diagonalize the centered compression.
This identifies the polynomial trace of the split operator with the
usual finite spectral traces and preserves the strict spectral bound.
-/

@[expose] public section
noncomputable section
open Set Filter Topology ContinuousLinearMap InnerProductSpace Polynomial UnitAddTorus
open scoped Classical InnerProductSpace lp ComplexOrder MatrixOrder Matrix
open Lattice.Symbol
open Lattice.SiteMask
open Lattice.SitePower (FiniteSpace lift lower compression)
open Lattice.WarmCut (Operator center trim splitAt)
open Continuum.TraceWeight (Represents)
namespace Lattice.WarmFinite

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

theorem occupation_compression_matrix (ha : Occupation a) (S : Finset (d → ℤ)) :
    (compression (LatticeFourier.op ha) S).toLinearMap =
      (Crystal.compression (coeff a) S).toEuclideanLin := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  apply (LinearMap.toMatrix (EuclideanSpace.basisFun S ℂ).toBasis
    (EuclideanSpace.basisFun S ℂ).toBasis).injective
  rw [LinearMap.toMatrix_toLin]
  apply Matrix.ext
  intro i j
  rw [LinearMap.toMatrix_apply]
  change (compression (LatticeFourier.op ha) S (EuclideanSpace.basisFun S ℂ j)) i = _
  rw [← EuclideanSpace.basisFun_inner S ℂ]
  exact (SiteMask.compression_entry S (LatticeFourier.op ha) i j).trans
    (LatticeFourier.entry ha i j)

theorem occupation_eigen_action (ha : Occupation a) (S : Finset (d → ℤ)) (i : S) :
    let H := (Gram.positive ha S).isHermitian
    compression (LatticeFourier.op ha) S (H.eigenvectorBasis i) =
      (H.eigenvalues i : ℝ) • H.eigenvectorBasis i := by
  let H := (Gram.positive ha S).isHermitian
  change (compression (LatticeFourier.op ha) S).toLinearMap (H.eigenvectorBasis i) = _
  rw [occupation_compression_matrix,Matrix.toLpLin_apply]
  change WithLp.toLp 2 (Crystal.compression (coeff a) S *ᵥ ⇑(H.eigenvectorBasis i)) = _
  rw [H.mulVec_eigenvectorBasis,WithLp.toLp_smul,WithLp.toLp_ofLp]

theorem center_eigen_action (ha : Occupation a) (S : Finset (d → ℤ)) (i : S) :
    let H := (Gram.positive ha S).isHermitian
    compression (center ha) S (H.eigenvectorBasis i) =
      (2*H.eigenvalues i-1 : ℝ) • H.eigenvectorBasis i := by
  let H := (Gram.positive ha S).isHermitian
  let v := H.eigenvectorBasis i
  change lower S ((center ha) (lift S v)) = (2*H.eigenvalues i-1 : ℝ) • v
  have e : lower S (lift S v) = v := DFunLike.congr_fun (adjoint_embed S) v
  rw [WarmCut.center,sub_apply,smul_apply,one_apply_eq_self,map_sub,map_smul_of_tower,e]
  change (2:ℝ) • (compression (LatticeFourier.op ha) S v)-v = _
  rw [occupation_eigen_action ha S i,smul_smul,sub_smul,one_smul]

theorem polynomial_eigen_action {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : E →L[ℂ] E} {v : E} {z : ℝ} (h : X v = z • v) (p : ℝ[X]) :
    (aeval X p) v = (p.eval z) • v := by
  have hp (n : ℕ) : (X^n) v = (z^n : ℝ) • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,mul_apply_eq_comp,h,map_smul_of_tower,ih,smul_smul]
      rw [mul_comm z,pow_succ]
  rw [aeval_eq_sum_range,eval_eq_sum_range,Finset.sum_smul]
  simp only [sum_apply,smul_apply,hp,smul_smul]

theorem finiteDiagonal_center (ha : Occupation a) (S : Finset (d → ℤ)) (p : ℝ[X]) :
    finiteDiagonal (center ha) S p =
      (SiteTrace.trace ha (fun s => p.eval (2*s-1)) S : ℂ) := by
  let H := (Gram.positive ha S).isHermitian
  let Y := aeval (compression (center ha) S) p
  unfold finiteDiagonal
  change (∑ i : S, ⟪EuclideanSpace.basisFun S ℂ i,Y (EuclideanSpace.basisFun S ℂ i)⟫_ℂ) = _
  calc
    _ = LinearMap.trace ℂ (FiniteSpace S) Y.toLinearMap :=
      (LinearMap.trace_eq_sum_inner Y.toLinearMap (EuclideanSpace.basisFun S ℂ)).symm
    _ = ∑ i : S, ⟪H.eigenvectorBasis i,Y (H.eigenvectorBasis i)⟫_ℂ :=
      LinearMap.trace_eq_sum_inner Y.toLinearMap H.eigenvectorBasis
    _ = _ := ?_
  unfold SiteTrace.trace
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e : Y (H.eigenvectorBasis i) = p.eval (2*H.eigenvalues i-1) • H.eigenvectorBasis i :=
    polynomial_eigen_action (center_eigen_action ha S i) p
  change ⟪H.eigenvectorBasis i,Y (H.eigenvectorBasis i)⟫_ℂ = _
  rw [e,RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_right,
    inner_self_eq_norm_sq_to_K,H.eigenvectorBasis.orthonormal.norm_eq_one]
  simp

/-- The trace weight of the polynomial difference after splitting
a finite window is exactly the difference of its finite spectral traces. -/
theorem trace_identity (ha : Occupation a) (E U : Finset (d → ℤ)) (h : E ⊆ U)
    (p : ℝ[X]) {F : Operator (d → ℤ) →L[ℂ] ℂ}
    (hF : Represents (aeval (splitAt E (trim (U : Set (d → ℤ)) (center ha))) p -
      aeval (trim (U : Set (d → ℤ)) (center ha)) p) F) :
    F 1 = ((SiteTrace.trace ha (fun s => p.eval (2*s-1)) E +
      SiteTrace.trace ha (fun s => p.eval (2*s-1)) (U \ E) -
      SiteTrace.trace ha (fun s => p.eval (2*s-1)) U : ℝ):ℂ) := by
  rw [finite_diagonal_identity E U h (center ha) p hF,
    finiteDiagonal_center,finiteDiagonal_center,finiteDiagonal_center,
    Complex.ofReal_sub,Complex.ofReal_add]
  have hd : (fun a b : d → ℤ => Fintype.decidablePiFintype a b) = Classical.decEq _ :=
    Subsingleton.elim _ _
  rw [hd]

/-- A uniform scalar gap from the occupation endpoints remains a
uniform bound for every centered finite compression eigenvalue. -/
theorem spectral_interval (ha : Occupation a) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (bound : ∀ t, |2*a t-1| ≤ ρ) (S : Finset (d → ℤ)) (i : S) :
    |2*(Gram.positive ha S).isHermitian.eigenvalues i-1| ≤ ρ := by
  let H := (Gram.positive ha S).isHermitian
  let v := H.eigenvectorBasis i
  have n : ‖v‖ = 1 := H.eigenvectorBasis.orthonormal.norm_eq_one i
  have b := WarmCut.trim_bound (S : Set (d → ℤ)) (center ha)
    (WarmCut.center_bound ha hρ bound)
  have q := (trim (S : Set (d → ℤ)) (center ha)).le_of_opNorm_le b (lift S v)
  rw [trim_lift] at q
  change ‖embed S (compression (center ha) S v)‖ ≤ ρ*‖embed S v‖ at q
  rw [(embed S).norm_map,(embed S).norm_map,center_eigen_action ha S i,norm_smul,
    Real.norm_eq_abs,n,mul_one,mul_one] at q
  exact q

#print axioms trace_identity
#print axioms spectral_interval

end Lattice.WarmFinite
