module

public import Lattice.SectorInverseProjection
public import Mathlib.Analysis.Complex.Trigonometric

@[expose] public section

noncomputable section

open scoped InnerProductSpace Classical ComplexConjugate
open ContinuousLinearMap InnerProductSpace

namespace Lattice.SectorInverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Rotate the two endpoints of the tilted occupation spectrum to the
opposite angles ±Im(z)/2. -/
def rotation (z : ℂ) : ℂ := Complex.exp ((-(z.im / 2) : ℝ) * Complex.I)

/-- Uniform coercivity margin of the tilted occupation operator. -/
def margin (z : ℂ) : ℝ := Real.cos (z.im / 2) * min 1 (Real.exp z.re)

def tilt (A : E →L[ℂ] E) (z : ℂ) : E →L[ℂ] E := 1 + (Complex.exp z - 1) • A

theorem rotation_norm (z : ℂ) : ‖rotation z‖ = 1 := by
  rw [rotation, Complex.norm_exp_ofReal_mul_I]

theorem rotation_re (z : ℂ) : (rotation z).re = Real.cos (z.im / 2) := by
  rw [rotation, Complex.exp_re]
  simp [Complex.mul_re, Complex.mul_im]

theorem rotation_exp_re (z : ℂ) : (rotation z * Complex.exp z).re =
    Real.exp z.re * Real.cos (z.im / 2) := by
  rw [rotation, ← Complex.exp_add, Complex.exp_re]
  have h : ((-(z.im / 2) : ℝ) * Complex.I + z).im = z.im / 2 := by
    simp [Complex.mul_im]
    ring
  rw [h]
  simp [Complex.mul_re]

theorem cosine_positive {z : ℂ} (hz : |z.im| < Real.pi) : 0 < Real.cos (z.im / 2) := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hz
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

theorem margin_positive {z : ℂ} (hz : |z.im| < Real.pi) : 0 < margin z :=
  mul_pos (cosine_positive hz) (lt_min zero_lt_one (Real.exp_pos _))

theorem margin_le_rotation {z : ℂ} (hz : |z.im| < Real.pi) : margin z ≤ (rotation z).re := by
  rw [margin, rotation_re]
  exact mul_le_of_le_one_right (cosine_positive hz).le (min_le_left _ _)

theorem margin_le_rotation_exp {z : ℂ} (hz : |z.im| < Real.pi) :
    margin z ≤ (rotation z * Complex.exp z).re := by
  rw [margin, rotation_exp_re, mul_comm (Real.exp z.re)]
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) (cosine_positive hz).le

/-- Positive contraction pencils are uniformly coercive throughout the
open strip |Im z| < π, on finite- or infinite-dimensional Hilbert spaces. -/
theorem sector_tilt {A : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    (h : ∀ x : E, (inner ℂ x (A x)).re ∈ Set.Icc 0 (‖x‖ ^ 2))
    {z : ℂ} (hz : |z.im| < Real.pi) : Sector (tilt A z) (rotation z) (margin z) := by
  refine ⟨rotation_norm z, margin_positive hz, fun x ↦ ?_⟩
  let a := (inner ℂ x (A x)).re
  have ha : inner ℂ x (A x) = (a : ℂ) := by
    apply Complex.ext
    · simp [a]
    · simpa using hA.isSymmetric.im_inner_self_apply x
  have hform : inner ℂ x ((rotation z • tilt A z) x) =
      rotation z * ((‖x‖ ^ 2 - a : ℝ) : ℂ) + rotation z * Complex.exp z * (a : ℂ) := by
    change inner ℂ x (rotation z • (x + (Complex.exp z - 1) • A x)) = _
    rw [inner_smul_right, inner_add_right, inner_smul_right, ha, inner_self_eq_norm_sq_to_K]
    push_cast
    ring_nf
    rw [add_sub_assoc]
    exact add_comm _ _
  rw [hform, Complex.add_re, Complex.mul_re, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have h1 := mul_le_mul_of_nonneg_right (margin_le_rotation hz) (sub_nonneg.mpr (h x).2)
  have h2 := mul_le_mul_of_nonneg_right (margin_le_rotation_exp hz) (h x).1
  change margin z * (‖x‖ ^ 2 - a) ≤ (rotation z).re * (‖x‖ ^ 2 - a) at h1
  change margin z * a ≤ (rotation z * Complex.exp z).re * a at h2
  rw [show margin z * ‖x‖ ^ 2 = margin z * (‖x‖ ^ 2 - a) + margin z * a by ring]
  exact add_le_add h1 h2

/-- Positivity of A and 1-A is an equivalent operator-order input for
the coercivity estimate. -/
theorem sector_tilt_positive {A : E →L[ℂ] E} (hA : A.IsPositive) (hB : (1 - A).IsPositive)
    {z : ℂ} (hz : |z.im| < Real.pi) : Sector (tilt A z) (rotation z) (margin z) := by
  apply sector_tilt hA.isSelfAdjoint _ hz
  intro x
  refine ⟨hA.re_inner_nonneg_right x, ?_⟩
  have hh := hB.re_inner_nonneg_right x
  change 0 ≤ (inner ℂ x (x - A x)).re at hh
  rw [inner_sub_right, Complex.sub_re] at hh
  have hh' : (inner ℂ x x).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [hh'] at hh
  exact sub_nonneg.mp hh

theorem tilt_isUnit {A : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    (h : ∀ x : E, (inner ℂ x (A x)).re ∈ Set.Icc 0 (‖x‖ ^ 2))
    {z : ℂ} (hz : |z.im| < Real.pi) : IsUnit (tilt A z) := isUnit (sector_tilt hA h hz)

theorem tilt_inverse_bound {A : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    (h : ∀ x : E, (inner ℂ x (A x)).re ∈ Set.Icc 0 (‖x‖ ^ 2))
    {z : ℂ} (hz : |z.im| < Real.pi) : ‖Ring.inverse (tilt A z)‖ ≤ (margin z)⁻¹ :=
  norm_inverse_le (sector_tilt hA h hz)

end Lattice.SectorInverse
