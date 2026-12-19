module

public import Lattice.LayerPick
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Invertibility on the open angular sector

A common rotation makes every diagonal weight have strictly positive
real part. Injectivity of the compression then follows from the
quadratic form and the isometry relation.
-/

@[expose] public section
noncomputable section
open scoped Matrix ComplexConjugate
namespace Lattice.LayerPick

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq κ] in
theorem quadratic_compressed (V : Matrix ι κ ℂ) (d : ι → ℂ) (x : κ → ℂ) :
    star x ⬝ᵥ ((compressed V d) *ᵥ x) =
      ∑ j, d j * (↑‖(V *ᵥ x) j‖ ^ 2 : ℂ) := by
  rw [compressed, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.star_mulVec, ← Matrix.mulVec_mulVec, dotProduct]
  apply Finset.sum_congr rfl; intro j _
  rw [Matrix.mulVec_diagonal, Pi.star_apply, ← Complex.conj_mul']
  change conj ((V *ᵥ x) j) * (d j * (V *ᵥ x) j) = _
  ring

theorem rotated_unit_det (V : Matrix ι κ ℂ) (d : ι → ℂ) (c : ℂ)
    (hV : Vᴴ * V = 1) (hc : ∀ j, 0 < (c * d j).re) :
    IsUnit (compressed V d).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  let u := x - y
  have hu : compressed V d *ᵥ u = 0 := by simp [u, Matrix.mulVec_sub, hxy]
  have he : (∑ j, (c * d j).re * ‖(V *ᵥ u) j‖ ^ 2) = 0 := by
    have hform := congrArg (fun w : ℂ => (c * w).re) (quadratic_compressed V d u)
    rw [hu, dotProduct_zero, mul_zero, Complex.zero_re,
      Finset.mul_sum, Complex.re_sum] at hform
    rw [hform]
    apply Finset.sum_congr rfl; intro j _
    rw [← mul_assoc, ← Complex.ofReal_pow, Complex.mul_re (c * d j), Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have hVu : V *ᵥ u = 0 := by
    funext j
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hc j).le (sq_nonneg _))).mp he j (Finset.mem_univ j)
    have hn : ‖(V *ᵥ u) j‖ = 0 := by
      rcases mul_eq_zero.mp hz with h | h
      · exact False.elim ((hc j).ne' h)
      · exact (mul_eq_zero.mp (by simpa only [pow_two] using h)).elim id id
    exact norm_eq_zero.mp hn
  have hu' : u = 0 := by
    calc
      u = (Vᴴ * V) *ᵥ u := by rw [hV, Matrix.one_mulVec]
      _ = Vᴴ *ᵥ (V *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hVu, Matrix.mulVec_zero]
  exact sub_eq_zero.mp hu'

private theorem exponential_rotated_positive (a : ℝ) (z : ℂ)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (ht : 0 ≤ z.im) (hp : z.im < Real.pi) :
    0 < (Complex.exp ((↑(-(z.im / 2)) : ℂ) * Complex.I) * Complex.exp (z * a)).re := by
  rw [← Complex.exp_add, Complex.exp_re]
  apply mul_pos (Real.exp_pos _)
  apply Real.cos_pos_of_mem_Ioo
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_add]
  have h₀ : 0 ≤ z.im * a := mul_nonneg ht ha₀
  have h₁ : z.im * a ≤ z.im := by simpa using mul_le_mul_of_nonneg_left ha₁ ht
  constructor <;> linarith

theorem exponential_unit_det (V : Matrix ι κ ℂ) (a : ι → ℝ) (z : ℂ)
    (hV : Vᴴ * V = 1) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1)
    (ht : 0 ≤ z.im) (hp : z.im < Real.pi) :
    IsUnit (compressed V (exponential a z)).det := by
  refine rotated_unit_det V (exponential a z) (Complex.exp ((↑(-(z.im / 2)) : ℂ) * Complex.I))
    hV fun j => ?_
  exact exponential_rotated_positive (a j) z (ha j).1 (ha j).2 ht hp

theorem compression_pick (V : Matrix ι κ ℂ) (a : ι → ℝ) (z : ℂ)
    (hV : Vᴴ * V = 1) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1)
    (ht : 0 ≤ z.im) (hp : z.im < Real.pi) :
    0 ≤ (∑ j, (a j : ℂ) * exponential a z j * response V (exponential a z) j j).im :=
  pick_nonnegative V a z ha ht hp.le (exponential_unit_det V a z hV ha ht hp)

theorem trace_compression (V : Matrix ι κ ℂ) (d : ι → ℂ) (a : ι → ℝ) :
    Matrix.trace ((compressed V d)⁻¹ * compressed V (fun j => (a j : ℂ) * d j)) =
      ∑ j, (a j : ℂ) * d j * response V d j j := by
  calc
    _ = Matrix.trace (((compressed V d)⁻¹ * Vᴴ * Matrix.diagonal (fun j => (a j : ℂ) * d j)) * V) := by
      congr 1; simp only [compressed, Matrix.mul_assoc]
    _ = Matrix.trace (V * ((compressed V d)⁻¹ * Vᴴ * Matrix.diagonal (fun j => (a j : ℂ) * d j))) :=
      Matrix.trace_mul_comm _ _
    _ = Matrix.trace (response V d * Matrix.diagonal (fun j => (a j : ℂ) * d j)) := by
      congr 1; simp only [response, Matrix.mul_assoc]
    _ = _ := by
      unfold Matrix.trace
      simp only [Matrix.diag_apply, Matrix.mul_diagonal]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem trace_pick (V : Matrix ι κ ℂ) (a : ι → ℝ) (z : ℂ)
    (hV : Vᴴ * V = 1) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1)
    (ht : 0 ≤ z.im) (hp : z.im < Real.pi) :
    0 ≤ (Matrix.trace ((compressed V (exponential a z))⁻¹ *
      compressed V (fun j => (a j : ℂ) * exponential a z j))).im := by
  rw [trace_compression]
  exact compression_pick V a z hV ha ht hp

end Lattice.LayerPick
