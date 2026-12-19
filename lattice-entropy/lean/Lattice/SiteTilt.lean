module

public import Lattice.SiteTiltScalar
public import Lattice.SiteTrace

/-!
# Finite occupation trace of the affine tilted response
-/

@[expose] public section
noncomputable section
open MeasureTheory Set UnitAddTorus Matrix
open scoped Classical ComplexOrder MatrixOrder ComplexConjugate
open Lattice.Crystal Lattice.Symbol
namespace Lattice.SiteTilt

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def M (A : Matrix ι ι ℂ) (z : ℂ) : Matrix ι ι ℂ :=
  1+(Complex.exp z-1) • A

def D (A : Matrix ι ι ℂ) (z : ℂ) : Matrix ι ι ℂ :=
  Complex.exp z • A

private def basis {A : Matrix ι ι ℂ} (h : A.IsHermitian) :=
  Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) h.eigenvectorUnitary

private def diagValue {A : Matrix ι ι ℂ} (h : A.IsHermitian) (z : ℂ) (i : ι) : ℂ :=
  1+(Complex.exp z-1)*(h.eigenvalues i:ℂ)

private theorem basis_spectral {A : Matrix ι ι ℂ} (h : A.IsHermitian) :
    A = basis h (Matrix.diagonal (fun i => (h.eigenvalues i:ℂ))) := by
  simpa only [basis,Function.comp_def,RCLike.ofReal_eq_complex_ofReal] using h.spectral_theorem

private theorem M_conjugate {A : Matrix ι ι ℂ} (h : A.IsHermitian) (z : ℂ) :
    M A z = basis h (Matrix.diagonal (diagValue h z)) := by
  calc
    M A z = basis h (1+(Complex.exp z-1) • Matrix.diagonal (fun i => (h.eigenvalues i:ℂ))) := by
      rw [M,map_add,map_one,map_smul,← basis_spectral h]
    _ = _ := by
      congr 1
      rw [← Matrix.diagonal_one,← Matrix.diagonal_smul,Matrix.diagonal_add]
      rfl

private theorem D_conjugate {A : Matrix ι ι ℂ} (h : A.IsHermitian) (z : ℂ) :
    D A z = basis h (Matrix.diagonal (fun i => Complex.exp z * (h.eigenvalues i:ℂ))) := by
  calc
    D A z = Complex.exp z • basis h (Matrix.diagonal (fun i => (h.eigenvalues i:ℂ))) :=
      congrArg (fun A' => Complex.exp z • A') (basis_spectral h)
    _ = _ := by rw [← map_smul,← Matrix.diagonal_smul]; rfl

private theorem left_inverse {A : Matrix ι ι ℂ} (h : A.IsHermitian) {z : ℂ}
    (p : |z.im| < Real.pi) (q : ∀ i, h.eigenvalues i ∈ Icc (0:ℝ) 1) :
    basis h (Matrix.diagonal (fun i => (diagValue h z i)⁻¹)) * M A z = 1 := by
  rw [M_conjugate h,← map_mul,Matrix.diagonal_mul_diagonal]
  have e : (fun i => (diagValue h z i)⁻¹ * diagValue h z i) = fun _ => 1 := by
    funext i
    exact inv_mul_cancel₀ (denominator p (q i))
  rw [e,Matrix.diagonal_one,map_one]

theorem invertible {A : Matrix ι ι ℂ} (h : A.IsHermitian) {z : ℂ}
    (p : |z.im| < Real.pi) (q : ∀ i, h.eigenvalues i ∈ Icc (0:ℝ) 1) :
    IsUnit (M A z).det := by
  rw [isUnit_iff_ne_zero]
  intro k
  have e := congrArg Matrix.det (left_inverse h p q)
  rw [Matrix.det_mul,Matrix.det_one,k,mul_zero] at e
  norm_num at e

theorem trace_scalar {A : Matrix ι ι ℂ} (h : A.IsHermitian) {z : ℂ}
    (p : |z.im| < Real.pi) (q : ∀ i, h.eigenvalues i ∈ Icc (0:ℝ) 1) :
    Matrix.trace ((M A z)⁻¹ * D A z) = ∑ i, scalar z (h.eigenvalues i) := by
  rw [Matrix.inv_eq_left_inv (left_inverse h p q),D_conjugate h,← map_mul,
    Matrix.diagonal_mul_diagonal]
  simp only [basis,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self,one_mul,Matrix.trace_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  unfold scalar diagValue
  rw [div_eq_mul_inv]
  ring

theorem atom_trace {A : Matrix ι ι ℂ} (h : A.IsHermitian)
    (q : ∀ i, h.eigenvalues i ∈ Icc (0:ℝ) 1)
    {y : ℝ} (p : 0 < y) (u : ℝ) :
    (∑ i, PoissonTest.atom y u (h.eigenvalues i)) =
      (Matrix.trace ((M A (field y u))⁻¹ * D A (field y u))).im := by
  have e := angle p u
  rw [trace_scalar h (by simpa only [abs_of_pos e.1] using e.2) q,Complex.im_sum]
  exact Finset.sum_congr rfl (fun i _ => scalar_atom p u _)

theorem spectrum_interval {A : Matrix ι ι ℂ} (h : A.PosSemidef)
    (q : (1-A).PosSemidef) (i : ι) :
    h.isHermitian.eigenvalues i ∈ Icc (0:ℝ) 1 := by
  refine ⟨h.eigenvalues_nonneg i,?_⟩
  let hA := h.isHermitian
  let v := hA.eigenvectorBasis i
  have g := q.re_dotProduct_nonneg (⇑v)
  have j : (RCLike.re (dotProduct (star (⇑v)) (⇑v)) : ℝ) = 1 := by
    rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,inner_self_eq_norm_sq_to_K]
    change (RCLike.re (↑‖v‖ ^ 2 : ℂ) : ℝ) = 1
    rw [hA.eigenvectorBasis.orthonormal.1 i]
    norm_num
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,map_sub,j,
    ← hA.eigenvalues_eq i] at g
  exact sub_nonneg.mp g

theorem contraction_invertible {A : Matrix ι ι ℂ} (h : A.PosSemidef)
    (q : (1-A).PosSemidef) {z : ℂ} (p : |z.im| < Real.pi) :
    IsUnit (M A z).det :=
  invertible h.isHermitian p (spectrum_interval h q)

theorem contraction_atom_trace {A : Matrix ι ι ℂ} (h : A.PosSemidef)
    (q : (1-A).PosSemidef) {y : ℝ} (p : 0 < y) (u : ℝ) :
    (∑ i, PoissonTest.atom y u (h.isHermitian.eigenvalues i)) =
      (Matrix.trace ((M A (field y u))⁻¹ * D A (field y u))).im :=
  atom_trace h.isHermitian (spectrum_interval h q) p u

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

theorem occupation_invertible (ha : Occupation a) (S : Finset (d → ℤ))
    {z : ℂ} (p : |z.im| < Real.pi) :
    IsUnit (M (compression (coeff a) S) z).det :=
  invertible (Gram.positive ha S).isHermitian p (SiteTrace.eigenvalue_mem ha S)

theorem occupation_trace (ha : Occupation a) (S : Finset (d → ℤ))
    {y : ℝ} (p : 0 < y) (u : ℝ) :
    SiteTrace.trace ha (PoissonTest.atom y u) S =
      (Matrix.trace ((M (compression (coeff a) S) (field y u))⁻¹ *
        D (compression (coeff a) S) (field y u))).im :=
  atom_trace (Gram.positive ha S).isHermitian (SiteTrace.eigenvalue_mem ha S) p u

end Lattice.SiteTilt
