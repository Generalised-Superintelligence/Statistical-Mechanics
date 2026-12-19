module

public import Lattice.LayerSlope

/-!
# A uniform sector bound for finite contractions

The lower bound is independent of the dimension and the isometry. It
also shows invertibility throughout the open strip.
-/

@[expose] public section
noncomputable section
open scoped Matrix ComplexConjugate ComplexOrder
namespace Lattice.LayerSlope

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def rotation (z : ℂ) : ℂ := Complex.exp ((↑(-(z.im / 2)) : ℂ) * Complex.I)

def sectorMargin (z : ℂ) : ℝ := Real.cos (z.im / 2) * min 1 (Real.exp z.re)

theorem sectorMargin_positive (z : ℂ) (hz : |z.im| < Real.pi) : 0 < sectorMargin z := by
  have h := abs_lt.mp hz
  exact mul_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1], by linarith [h.2]⟩)
    (lt_min (by norm_num) (Real.exp_pos _))

theorem scalar_sector (a : ℝ) (z : ℂ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hz : |z.im| < Real.pi) :
    sectorMargin z ≤ (rotation z * Complex.exp (z * a)).re := by
  rw [rotation, ← Complex.exp_add, Complex.exp_re]
  simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, zero_add, sub_zero, add_zero]
  have hangle : |-(z.im / 2) + z.im * a| ≤ |z.im| / 2 := by
    rw [show -(z.im / 2) + z.im * a = z.im * (a - 1/2) by ring, abs_mul,
      show |z.im| / 2 = |z.im| * (1/2) by ring]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (-(z.im / 2) + z.im * a))
    (show |z.im| / 2 ≤ Real.pi by linarith [Real.pi_pos]) hangle
  rw [Real.cos_abs, ← show |z.im / 2| = |z.im| / 2 by rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)],
      Real.cos_abs] at hcos
  have hc : 0 ≤ Real.cos (z.im / 2) := (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_lt.mp hz).1], by linarith [(abs_lt.mp hz).2]⟩).le
  have hmin : min 1 (Real.exp z.re) ≤ Real.exp (z.re * a) := by
    by_cases hp : 0 ≤ z.re
    · exact (min_le_left _ _).trans (Real.one_le_exp_iff.mpr (mul_nonneg hp ha₀))
    · exact (min_le_right _ _).trans (Real.exp_monotone (by
        simpa using mul_le_mul_of_nonpos_left ha₁ (le_of_not_ge hp)))
  unfold sectorMargin
  calc
    _ ≤ Real.cos (z.im / 2) * Real.exp (z.re * a) := mul_le_mul_of_nonneg_left hmin hc
    _ ≤ Real.exp (z.re * a) * Real.cos (-(z.im/2) + z.im*a) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le

omit [DecidableEq κ] in
theorem rotated_quadratic (V : Matrix ι κ ℂ) (d : ι → ℂ) (c : ℂ) (x : κ → ℂ) :
    (c * (star x ⬝ᵥ (Lattice.LayerPick.compressed V d *ᵥ x))).re =
      ∑ j, (c * d j).re * ‖(V *ᵥ x) j‖ ^ 2 := by
  rw [Lattice.LayerPick.quadratic_compressed, Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [← mul_assoc, ← Complex.ofReal_pow, Complex.mul_re (c * d j),
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem isometry_square_sum (V : Matrix ι κ ℂ) (hV : Vᴴ * V = 1)
    (x : κ → ℂ) : ∑ j, ‖(V *ᵥ x) j‖ ^ 2 = ‖(WithLp.toLp 2 x : EuclideanSpace ℂ κ)‖ ^ 2 := by
  have h := rotated_quadratic V (fun _ => 1) 1 x
  simp only [one_mul, Complex.one_re, Lattice.LayerPick.compressed, Matrix.diagonal_one,
    Matrix.mul_one, hV, Matrix.one_mulVec] at h
  rw [← h, dotProduct_comm]
  change ((WithLp.ofLp (WithLp.toLp 2 x : EuclideanSpace ℂ κ)) ⬝ᵥ
    star (WithLp.ofLp (WithLp.toLp 2 x : EuclideanSpace ℂ κ))).re = _
  rw [← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]
  change (((‖(WithLp.toLp 2 x : EuclideanSpace ℂ κ)‖ : ℝ) : ℂ) ^ 2).re = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

theorem diagonal_sector (V : Matrix ι κ ℂ) (hV : Vᴴ * V = 1)
    (a : ι → ℝ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (z : ℂ) (hz : |z.im| < Real.pi)
    (x : κ → ℂ) :
    sectorMargin z * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ κ)‖ ^ 2 ≤
      (rotation z * (star x ⬝ᵥ (Lattice.LayerPick.compressed V (Lattice.LayerPick.exponential a z) *ᵥ x))).re := by
  rw [rotated_quadratic, ← isometry_square_sum V hV x, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_right (scalar_sector (a j) z (ha j).1 (ha j).2 hz) (sq_nonneg _)

theorem sector_bound (G : Matrix ι ι ℂ) (hG : G.PosSemidef) (hC : (1-G).PosSemidef)
    (V : Matrix ι κ ℂ) (hV : Vᴴ * V = 1) (z : ℂ) (hz : |z.im| < Real.pi)
    (x : κ → ℂ) :
    sectorMargin z * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ κ)‖ ^ 2 ≤
      (rotation z * (star x ⬝ᵥ (exponentialCompression G V z *ᵥ x))).re := by
  rw [spectral_compression G hG.1]
  exact diagonal_sector _ (spectral_isometry G hG.1 V hV) _ (eigenvalue_bounds G hG hC) z hz x

theorem strip_unit_det (G : Matrix ι ι ℂ) (hG : G.PosSemidef) (hC : (1-G).PosSemidef)
    (V : Matrix ι κ ℂ) (hV : Vᴴ * V = 1) (z : ℂ) (hz : |z.im| < Real.pi) :
    IsUnit (exponentialCompression G V z).det := by
  rw [spectral_compression G hG.1]
  refine Lattice.LayerPick.rotated_unit_det _ _ (rotation z) (spectral_isometry G hG.1 V hV) fun j => ?_
  exact (sectorMargin_positive z hz).trans_le
    (scalar_sector _ z (eigenvalue_bounds G hG hC j).1 (eigenvalue_bounds G hG hC j).2 hz)

end Lattice.LayerSlope
