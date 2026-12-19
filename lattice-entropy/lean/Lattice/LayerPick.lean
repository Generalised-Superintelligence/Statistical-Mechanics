module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# The finite compression Pick identity

The two inverse identities give respectively the column and row norm
expansions of the diagonal response. Their average is the signed
two-index representation for the imaginary part of the derivative.
-/

@[expose] public section
noncomputable section
open scoped Matrix ComplexConjugate
namespace Lattice.LayerPick

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def compressed (V : Matrix ι κ ℂ) (d : ι → ℂ) : Matrix κ κ ℂ :=
  Vᴴ * Matrix.diagonal d * V

def response (V : Matrix ι κ ℂ) (d : ι → ℂ) : Matrix ι ι ℂ :=
  V * (compressed V d)⁻¹ * Vᴴ

omit [Fintype κ] [DecidableEq κ] in
theorem adjoint_compressed (V : Matrix ι κ ℂ) (d : ι → ℂ) :
    (compressed V d)ᴴ = Vᴴ * (Matrix.diagonal d)ᴴ * V := by
  simp only [compressed, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem adjoint_response (V : Matrix ι κ ℂ) (d : ι → ℂ) :
    (response V d)ᴴ = V * ((compressed V d)⁻¹)ᴴ * Vᴴ := by
  simp only [response, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem column_identity (V : Matrix ι κ ℂ) (d : ι → ℂ)
    (h : IsUnit (compressed V d).det) :
    (response V d)ᴴ * (Matrix.diagonal d)ᴴ * response V d = response V d := by
  have hi : ((compressed V d)⁻¹)ᴴ * (compressed V d)ᴴ = 1 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using
      congrArg Matrix.conjTranspose (Matrix.mul_nonsing_inv (compressed V d) h)
  calc
    _ = V * ((((compressed V d)⁻¹)ᴴ * (Vᴴ * (Matrix.diagonal d)ᴴ * V)) *
        (compressed V d)⁻¹) * Vᴴ := by
      rw [adjoint_response]; simp only [response, Matrix.mul_assoc]
    _ = response V d := by rw [← adjoint_compressed, hi, one_mul]; rfl

theorem row_identity (V : Matrix ι κ ℂ) (d : ι → ℂ)
    (h : IsUnit (compressed V d).det) :
    response V d * (Matrix.diagonal d)ᴴ * (response V d)ᴴ = response V d := by
  have hi : (compressed V d)ᴴ * ((compressed V d)⁻¹)ᴴ = 1 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using
      congrArg Matrix.conjTranspose (Matrix.nonsing_inv_mul (compressed V d) h)
  calc
    _ = V * ((compressed V d)⁻¹ * ((Vᴴ * (Matrix.diagonal d)ᴴ * V) *
        ((compressed V d)⁻¹)ᴴ)) * Vᴴ := by
      rw [adjoint_response]; simp only [response, Matrix.mul_assoc]
    _ = response V d := by rw [← adjoint_compressed, hi, mul_one]; rfl

private theorem weight_column (u v r : ℂ) :
    (u * (conj r * conj v * r)).im = (u * conj v).im * ‖r‖ ^ 2 := by
  calc
    _ = ((u * conj v) * (conj r * r)).im := by congr 1; ring
    _ = _ := by
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

private theorem weight_row (u v r : ℂ) :
    (u * (r * conj v * conj r)).im = (u * conj v).im * ‖r‖ ^ 2 := by
  rw [show r * conj v * conj r = conj r * conj v * r by ring]
  exact weight_column u v r

theorem column_diagonal (V : Matrix ι κ ℂ) (d : ι → ℂ)
    (h : IsUnit (compressed V d).det) (j : ι) :
    (d j * response V d j j).im = ∑ l, (d j * conj (d l)).im * ‖response V d l j‖ ^ 2 := by
  have e := congrArg (fun T : Matrix ι ι ℂ => T j j) (column_identity V d h)
  rw [← e, Matrix.mul_apply]
  simp only [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
    Finset.mul_sum, Complex.im_sum]
  exact Finset.sum_congr rfl fun l _ => weight_column _ _ _

theorem row_diagonal (V : Matrix ι κ ℂ) (d : ι → ℂ)
    (h : IsUnit (compressed V d).det) (j : ι) :
    (d j * response V d j j).im = ∑ l, (d j * conj (d l)).im * ‖response V d j l‖ ^ 2 := by
  have e := congrArg (fun T : Matrix ι ι ℂ => T j j) (row_identity V d h)
  rw [← e, Matrix.mul_apply]
  simp only [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
    Finset.mul_sum, Complex.im_sum]
  exact Finset.sum_congr rfl fun l _ => weight_row _ _ _

theorem signed_sum (V : Matrix ι κ ℂ) (d : ι → ℂ) (a : ι → ℝ)
    (h : IsUnit (compressed V d).det) :
    (∑ j, (a j : ℂ) * d j * response V d j j).im =
      (1 / 2) * ∑ j, ∑ l, (a j - a l) * (d j * conj (d l)).im * ‖response V d l j‖ ^ 2 := by
  have hs : (∑ j, (a j : ℂ) * d j * response V d j j).im =
      ∑ j, a j * (d j * response V d j j).im := by
    rw [Complex.im_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc, Complex.mul_im]; simp
  have hc : (∑ j, (a j : ℂ) * d j * response V d j j).im =
      ∑ j, ∑ l, a j * (d j * conj (d l)).im * ‖response V d l j‖ ^ 2 := by
    rw [hs]; apply Finset.sum_congr rfl; intro j _
    rw [column_diagonal V d h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hr : (∑ j, (a j : ℂ) * d j * response V d j j).im =
      ∑ j, ∑ l, -(a l * (d j * conj (d l)).im * ‖response V d l j‖ ^ 2) := by
    rw [hs]
    simp only [row_diagonal V d h, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro l _
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hsum : (∑ j, ∑ l, (a j - a l) * (d j * conj (d l)).im * ‖response V d l j‖ ^ 2) =
      (∑ j, ∑ l, a j * (d j * conj (d l)).im * ‖response V d l j‖ ^ 2) +
      ∑ j, ∑ l, -(a l * (d j * conj (d l)).im * ‖response V d l j‖ ^ 2) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro l _
    ring
  rw [hsum, ← hc, ← hr]
  ring

def exponential (a : ι → ℝ) (z : ℂ) : ι → ℂ := fun j => Complex.exp (z * a j)

private theorem imaginary_exponential (u v : ℝ) (z : ℂ) :
    (Complex.exp (z * u) * conj (Complex.exp (z * v))).im =
      Real.sin ((u - v) * z.im) * ‖Complex.exp (z * u) * Complex.exp (z * v)‖ := by
  rw [← Complex.exp_conj, ← Complex.exp_add, Complex.exp_im, ← Complex.exp_add, Complex.norm_exp]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, zero_add]
  rw [show z.im * u + -(z.im * v) = (u-v) * z.im by ring, mul_comm]

theorem pick_identity (V : Matrix ι κ ℂ) (a : ι → ℝ) (z : ℂ)
    (h : IsUnit (compressed V (exponential a z)).det) :
    (∑ j, (a j : ℂ) * exponential a z j * response V (exponential a z) j j).im =
      (1 / 2) * ∑ j, ∑ l, (a j - a l) * Real.sin ((a j - a l) * z.im) *
        ‖exponential a z j * exponential a z l‖ * ‖response V (exponential a z) l j‖ ^ 2 := by
  rw [signed_sum V (exponential a z) a h]
  congr 1
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro l _
  unfold exponential
  rw [imaginary_exponential]
  ring

private theorem angle_sign {u θ : ℝ} (hl : -1 ≤ u) (hu : u ≤ 1)
    (ht : 0 ≤ θ) (hp : θ ≤ Real.pi) : 0 ≤ u * Real.sin (u * θ) := by
  by_cases h : 0 ≤ u
  · exact mul_nonneg h (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg h ht)
      ((mul_le_mul_of_nonneg_right hu ht).trans (by simpa using hp)))
  · have h' : 0 ≤ -u := by linarith
    have h'' : -u ≤ 1 := by linarith
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg h' ht)
      ((mul_le_mul_of_nonneg_right h'' ht).trans (by simpa using hp))
    rw [neg_mul, Real.sin_neg] at hs
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

theorem pick_nonnegative (V : Matrix ι κ ℂ) (a : ι → ℝ) (z : ℂ)
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (ht : 0 ≤ z.im) (hp : z.im ≤ Real.pi)
    (h : IsUnit (compressed V (exponential a z)).det) :
    0 ≤ (∑ j, (a j : ℂ) * exponential a z j * response V (exponential a z) j j).im := by
  rw [pick_identity V a z h]
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg; intro j _
  apply Finset.sum_nonneg; intro l _
  exact mul_nonneg (mul_nonneg (angle_sign (by linarith [(ha j).1, (ha l).2])
    (by linarith [(ha j).2, (ha l).1]) ht hp) (norm_nonneg _)) (sq_nonneg _)

end Lattice.LayerPick
