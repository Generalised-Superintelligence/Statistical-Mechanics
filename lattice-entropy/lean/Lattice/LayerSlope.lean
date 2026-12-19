module

public import Lattice.LayerPickInvertible
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The Pick property for a finite Hermitian contraction

The spectral theorem reduces the compressed exponential and its
compressed derivative to the diagonal Pick identity.
-/

@[expose] public section
noncomputable section
open scoped Matrix ComplexConjugate ComplexOrder
open NormedSpace
namespace Lattice.LayerSlope

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def exponentialCompression (G : Matrix ι ι ℂ) (V : Matrix ι κ ℂ) (z : ℂ) : Matrix κ κ ℂ :=
  Vᴴ * exp (z • G) * V

def derivativeCompression (G : Matrix ι ι ℂ) (V : Matrix ι κ ℂ) (z : ℂ) : Matrix κ κ ℂ :=
  Vᴴ * (G * exp (z • G)) * V

omit [Fintype κ] [DecidableEq κ] in
theorem eigenvalue_bounds (G : Matrix ι ι ℂ) (hG : G.PosSemidef) (hC : (1-G).PosSemidef)
    (j : ι) : 0 ≤ hG.1.eigenvalues j ∧ hG.1.eigenvalues j ≤ 1 := by
  refine ⟨hG.eigenvalues_nonneg j, ?_⟩
  let e := hG.1.eigenvectorBasis j
  have h := hC.re_dotProduct_nonneg (⇑e)
  change 0 ≤ (star (⇑e) ⬝ᵥ ((1-G) *ᵥ ⇑e)).re at h
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re] at h
  have he : (star (⇑e) ⬝ᵥ ⇑e).re = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]
    simp [e, hG.1.eigenvectorBasis.orthonormal.1 j]
  have heigen := hG.1.eigenvalues_eq j
  change hG.1.eigenvalues j = (star (⇑e) ⬝ᵥ (G *ᵥ ⇑e)).re at heigen
  rw [he, ← heigen] at h
  linarith

omit [Fintype κ] [DecidableEq κ] in
theorem spectral_exponential (G : Matrix ι ι ℂ) (hG : G.IsHermitian) (z : ℂ) :
    exp (z • G) = (hG.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (Lattice.LayerPick.exponential hG.eigenvalues z) *
      (hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  let U := (hG.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : IsUnit U := Unitary.isUnit_coe
  have hUi : U⁻¹ = Uᴴ := by
    exact Matrix.inv_eq_left_inv (Unitary.coe_star_mul_self hG.eigenvectorUnitary)
  have hdiag : G = U * Matrix.diagonal (fun j => (hG.eigenvalues j : ℂ)) * Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      RCLike.ofReal_eq_complex_ofReal, Function.comp_def, U] using hG.spectral_theorem
  have hscaled : z • G = U * Matrix.diagonal (fun j => z * (hG.eigenvalues j : ℂ)) * U⁻¹ := by
    calc
      z • G = z • (U * Matrix.diagonal (fun j => (hG.eigenvalues j : ℂ)) * Uᴴ) := congrArg (z • ·) hdiag
      _ = _ := by
        rw [hUi, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
        rfl
  have he : exp (fun j => z * (hG.eigenvalues j : ℂ)) =
      Lattice.LayerPick.exponential hG.eigenvalues z := by
    rw [Pi.exp_def]
    funext j
    exact (congrFun Complex.exp_eq_exp_ℂ _).symm
  rw [hscaled, Matrix.exp_conj _ _ hU, hUi, Matrix.exp_diagonal, he]

omit [Fintype κ] [DecidableEq κ] in
theorem spectral_compression (G : Matrix ι ι ℂ) (hG : G.IsHermitian)
    (V : Matrix ι κ ℂ) (z : ℂ) :
    exponentialCompression G V z = Lattice.LayerPick.compressed
      ((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * V) (Lattice.LayerPick.exponential hG.eigenvalues z) := by
  rw [exponentialCompression, spectral_exponential G hG]
  simp only [Lattice.LayerPick.compressed, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

omit [Fintype κ] [DecidableEq κ] in
theorem spectral_derivative (G : Matrix ι ι ℂ) (hG : G.IsHermitian)
    (V : Matrix ι κ ℂ) (z : ℂ) :
    derivativeCompression G V z = Lattice.LayerPick.compressed
      ((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * V)
      (fun j => (hG.eigenvalues j : ℂ) * Lattice.LayerPick.exponential hG.eigenvalues z j) := by
  let U := (hG.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hG.eigenvectorUnitary
  have hdiag : G = U * Matrix.diagonal (fun j => (hG.eigenvalues j : ℂ)) * Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      RCLike.ofReal_eq_complex_ofReal, Function.comp_def, U] using hG.spectral_theorem
  have heq : G * exp (z • G) = U *
      Matrix.diagonal (fun j => (hG.eigenvalues j : ℂ) * Lattice.LayerPick.exponential hG.eigenvalues z j) * Uᴴ := by
    rw [spectral_exponential G hG]
    change G * (U * Matrix.diagonal (Lattice.LayerPick.exponential hG.eigenvalues z) * Uᴴ) = _
    nth_rw 1 [hdiag]
    calc
      _ = U * (Matrix.diagonal (fun j => (hG.eigenvalues j : ℂ)) *
        (Uᴴ * U) * Matrix.diagonal (Lattice.LayerPick.exponential hG.eigenvalues z)) * Uᴴ := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, mul_one, Matrix.diagonal_mul_diagonal]
  rw [derivativeCompression, heq]
  simp only [Lattice.LayerPick.compressed, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rfl

omit [Fintype κ] in
theorem spectral_isometry (G : Matrix ι ι ℂ) (hG : G.IsHermitian)
    (V : Matrix ι κ ℂ) (hV : Vᴴ * V = 1) :
    ((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * V)ᴴ *
      ((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * V) = 1 := by
  let U := (hG.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hG.eigenvectorUnitary
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  change Vᴴ * U * (Uᴴ * V) = 1
  rw [Matrix.mul_assoc Vᴴ, ← Matrix.mul_assoc U, hU, Matrix.one_mul, hV]

theorem exponential_unit_det (G : Matrix ι ι ℂ) (hG : G.PosSemidef) (hC : (1-G).PosSemidef)
    (V : Matrix ι κ ℂ) (hV : Vᴴ * V = 1) (z : ℂ)
    (ht : 0 ≤ z.im) (hp : z.im < Real.pi) :
    IsUnit (exponentialCompression G V z).det := by
  rw [spectral_compression G hG.1]
  exact Lattice.LayerPick.exponential_unit_det _ _ _ (spectral_isometry G hG.1 V hV)
    (eigenvalue_bounds G hG hC) ht hp

theorem trace_pick (G : Matrix ι ι ℂ) (hG : G.PosSemidef) (hC : (1-G).PosSemidef)
    (V : Matrix ι κ ℂ) (hV : Vᴴ * V = 1) (z : ℂ)
    (ht : 0 ≤ z.im) (hp : z.im < Real.pi) :
    0 ≤ (Matrix.trace ((exponentialCompression G V z)⁻¹ * derivativeCompression G V z)).im := by
  rw [spectral_compression G hG.1, spectral_derivative G hG.1]
  exact Lattice.LayerPick.trace_pick _ _ _ (spectral_isometry G hG.1 V hV)
    (eigenvalue_bounds G hG hC) ht hp

end Lattice.LayerSlope
