module

public import Lattice.LayerSlopeLimit

/-!
# Finite compressions with a general rectangular map

For a nonisometric map the sector bound carries its Gram matrix.
The Pick sign still holds whenever the compressed determinant is a unit.
-/

@[expose] public section
noncomputable section
open scoped Matrix ComplexConjugate ComplexOrder Topology
open Filter
namespace Lattice.LayerSlope

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq κ] in
theorem gram_square_sum (V : Matrix ι κ ℂ) (x : κ → ℂ) :
    ∑ j, ‖(V *ᵥ x) j‖ ^ 2 = (star x ⬝ᵥ ((Vᴴ * V) *ᵥ x)).re := by
  have h := rotated_quadratic V (fun _ => 1) 1 x
  simpa only [one_mul, Complex.one_re, Lattice.LayerPick.compressed, Matrix.diagonal_one,
    Matrix.mul_one] using h.symm

omit [DecidableEq κ] in
theorem diagonal_gram_sector (V : Matrix ι κ ℂ) (a : ι → ℝ)
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (z : ℂ) (hz : |z.im| < Real.pi) (x : κ → ℂ) :
    sectorMargin z * (star x ⬝ᵥ ((Vᴴ * V) *ᵥ x)).re ≤
      (rotation z * (star x ⬝ᵥ (Lattice.LayerPick.compressed V (Lattice.LayerPick.exponential a z) *ᵥ x))).re := by
  rw [rotated_quadratic, ← gram_square_sum V x, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (scalar_sector (a j) z (ha j).1 (ha j).2 hz) (sq_nonneg _)

omit [Fintype κ] [DecidableEq κ] in
theorem spectral_gram (G : Matrix ι ι ℂ) (hG : G.IsHermitian) (V : Matrix ι κ ℂ) :
    ((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * V)ᴴ *
      ((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * V) = Vᴴ * V := by
  let U := (hG.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hG.eigenvectorUnitary
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  change Vᴴ * U * (Uᴴ * V) = _
  rw [Matrix.mul_assoc Vᴴ, ← Matrix.mul_assoc U, hU, Matrix.one_mul]

omit [DecidableEq κ] in
theorem gram_sector_bound (G : Matrix ι ι ℂ) (hG : G.PosSemidef) (hC : (1-G).PosSemidef)
    (V : Matrix ι κ ℂ) (z : ℂ) (hz : |z.im| < Real.pi) (x : κ → ℂ) :
    sectorMargin z * (star x ⬝ᵥ ((Vᴴ * V) *ᵥ x)).re ≤
      (rotation z * (star x ⬝ᵥ (exponentialCompression G V z *ᵥ x))).re := by
  rw [spectral_compression G hG.1, ← spectral_gram G hG.1 V]
  exact diagonal_gram_sector _ _ (eigenvalue_bounds G hG hC) z hz x

theorem trace_pick_unit_det (G : Matrix ι ι ℂ) (hG : G.PosSemidef) (hC : (1-G).PosSemidef)
    (V : Matrix ι κ ℂ) (z : ℂ) (ht : 0 ≤ z.im) (hp : z.im < Real.pi)
    (hM : IsUnit (exponentialCompression G V z).det) :
    0 ≤ (Matrix.trace ((exponentialCompression G V z)⁻¹ * derivativeCompression G V z)).im := by
  rw [spectral_compression G hG.1] at hM
  rw [spectral_compression G hG.1, spectral_derivative G hG.1, Lattice.LayerPick.trace_compression]
  exact Lattice.LayerPick.pick_nonnegative _ _ _ (eigenvalue_bounds G hG hC) ht hp.le hM

omit [DecidableEq κ] in
theorem quadratic_real_limit {α : Type*} {l : Filter α} {M : α → Matrix κ κ ℂ} {B : Matrix κ κ ℂ}
    (hM : Tendsto M l (𝓝 B)) (x : κ → ℂ) :
    Tendsto (fun n => (star x ⬝ᵥ (M n *ᵥ x)).re) l (𝓝 ((star x ⬝ᵥ (B *ᵥ x)).re)) := by
  simpa only [rotation, Complex.zero_im, zero_div, neg_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_mul] using quadratic_limit hM 0 x

omit [DecidableEq κ] in
theorem quadratic_norm (x : κ → ℂ) :
    (star x ⬝ᵥ x).re = ‖(WithLp.toLp 2 x : EuclideanSpace ℂ κ)‖ ^ 2 := by
  rw [dotProduct_comm]
  change ((WithLp.ofLp (WithLp.toLp 2 x : EuclideanSpace ℂ κ)) ⬝ᵥ
    star (WithLp.ofLp (WithLp.toLp 2 x : EuclideanSpace ℂ κ))).re = _
  rw [← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]
  change (((‖(WithLp.toLp 2 x : EuclideanSpace ℂ κ)‖ : ℝ) : ℂ) ^ 2).re = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

theorem gram_compression_limit {α : Type*} {l : Filter α} [l.NeBot] {ι : α → Type*}
    [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (G : ∀ n, Matrix (ι n) (ι n) ℂ) (V : ∀ n, Matrix (ι n) κ ℂ)
    (hG : ∀ n, (G n).PosSemidef) (hC : ∀ n, (1-G n).PosSemidef)
    (hV : Tendsto (fun n => (V n)ᴴ * V n) l (𝓝 1)) (z : ℂ) (hz : |z.im| < Real.pi) (ht : 0 ≤ z.im)
    {B C : Matrix κ κ ℂ}
    (hM : Tendsto (fun n => exponentialCompression (G n) (V n) z) l (𝓝 B))
    (hD : Tendsto (fun n => derivativeCompression (G n) (V n) z) l (𝓝 C)) :
    IsUnit B.det ∧ 0 ≤ (Matrix.trace (B⁻¹ * C)).im := by
  have hb := unit_det_of_sector B z hz fun x => by
    have hv := (quadratic_real_limit hV x).const_mul (sectorMargin z)
    rw [Matrix.one_mulVec, quadratic_norm] at hv
    exact le_of_tendsto_of_tendsto hv (quadratic_limit hM z x)
      (Eventually.of_forall fun n => gram_sector_bound _ (hG n) (hC n) _ z hz x)
  have hdet : Tendsto (fun n => (exponentialCompression (G n) (V n) z).det) l (𝓝 B.det) :=
    continuous_id.matrix_det.continuousAt.tendsto.comp hM
  have hne : ∀ᶠ n in l, (exponentialCompression (G n) (V n) z).det ≠ 0 :=
    hdet.eventually_ne (IsUnit.ne_zero hb)
  refine ⟨hb, le_of_tendsto_of_tendsto tendsto_const_nhds (trace_limit hM hD hb) ?_⟩
  filter_upwards [hne] with n hn
  exact trace_pick_unit_det _ (hG n) (hC n) _ z ht (abs_lt.mp hz).2 (isUnit_iff_ne_zero.mpr hn)

end Lattice.LayerSlope
