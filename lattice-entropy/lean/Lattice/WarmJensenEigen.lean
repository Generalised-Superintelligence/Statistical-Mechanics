module

public import Lattice.WarmJensenDensity

@[expose] public section

noncomputable section
open MeasureTheory Set UnitAddTorus ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate InnerProductSpace MatrixOrder ComplexOrder
open Lattice.Symbol Lattice.Crystal

namespace Lattice.WarmJensen

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

omit [Fintype d] in
theorem ones : Occupation (fun _ : UnitAddTorus d ↦ (1 : ℝ)) := ⟨measurable_const, fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩

theorem mass_density (E : Finset (d → ℤ)) (v : EuclideanSpace ℂ E) :
    (∫ t, density E v t) = ‖v‖ ^ 2 := by
  have h1 := weighted_norm (ones (d := d)) E v
  simp only [one_mul] at h1
  let w (i : E) := Gram.vector (ones (d := d)) i.1
  have hG (i j : E) : (1 : Matrix E E ℂ) i j = inner ℂ (w i) (w j) := by
    rw [Gram.inner_eq (ones (d := d)), Matrix.one_apply]
    unfold coeff mFourierCoeff
    simp only [Complex.ofReal_one, smul_eq_mul, mul_one, Gram.unit, Subtype.val_inj]
  have hG' := ColdFrame.gram_factor w hG v
  change (ColdFrame.synth w).adjoint (ColdFrame.synth w v) = Matrix.toLpLin 2 2 (1 : Matrix E E ℂ) v at hG'
  rw [Matrix.toLpLin_one, LinearMap.id_apply] at hG'
  have he : inner ℂ (ColdFrame.synth w v) (ColdFrame.synth w v) = inner ℂ v v := by
    rw [← adjoint_inner_right, hG']
  have hr := congrArg Complex.re he
  change (inner ℂ (ColdFrame.synth w v) (ColdFrame.synth w v)).re = (inner ℂ v v).re at hr
  have hk (x : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) : (inner ℂ x x).re = ‖x‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [hk, show (inner ℂ v v).re = ‖v‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) v] at hr
  exact h1.trans hr

def eigBasis (ha : Occupation a) (E : Finset (d → ℤ)) : OrthonormalBasis E ℂ (EuclideanSpace ℂ E) :=
  (Gram.positive ha E).isHermitian.eigenvectorBasis

def level (ha : Occupation a) (E : Finset (d → ℤ)) (i : E) : ℝ :=
  (Gram.positive ha E).isHermitian.eigenvalues i

def rho (ha : Occupation a) (E : Finset (d → ℤ)) (i : E) (t : UnitAddTorus d) : ℝ :=
  density E (eigBasis ha E i) t

theorem rho_nonneg (ha : Occupation a) (E : Finset (d → ℤ)) (i : E) (t : UnitAddTorus d) :
    0 ≤ rho ha E i t := density_nonneg _ _ _

theorem integrable_rho_mul (ha : Occupation a) (E : Finset (d → ℤ)) (i : E)
    {f : UnitAddTorus d → ℝ} (hf : Integrable f) : Integrable (fun t ↦ f t * rho ha E i t) :=
  integrable_density_mul _ _ hf

theorem integral_rho (ha : Occupation a) (E : Finset (d → ℤ)) (i : E) : ∫ t, rho ha E i t = 1 := by
  change (∫ t, density E (eigBasis ha E i) t) = 1
  rw [mass_density, (eigBasis ha E).orthonormal.norm_eq_one i, one_pow]

theorem integral_a_rho (ha : Occupation a) (E : Finset (d → ℤ)) (i : E) :
    ∫ t, a t * rho ha E i t = level ha E i := by
  change (∫ t, a t * density E (eigBasis ha E i) t) = level ha E i
  rw [weighted_norm ha]
  let w (j : E) := Gram.vector ha j.1
  let hM := (Gram.positive ha E).isHermitian
  have hG (j k : E) : compression (coeff a) E j k = inner ℂ (w j) (w k) := (Gram.inner_eq ha j.1 k.1).symm
  have he := ColdFrame.eig_inner w hM hG i i
  rw [ite_eq_left rfl, ColdFrame.eigImage] at he
  have hr := congrArg Complex.re he
  change (inner ℂ (ColdFrame.synth w (hM.eigenvectorBasis i)) (ColdFrame.synth w (hM.eigenvectorBasis i))).re =
    (Complex.ofReal (level ha E i)).re at hr
  rw [show (inner ℂ (ColdFrame.synth w (hM.eigenvectorBasis i)) (ColdFrame.synth w (hM.eigenvectorBasis i))).re =
    ‖ColdFrame.synth w (hM.eigenvectorBasis i)‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _, Complex.ofReal_re] at hr
  exact hr

theorem level_mem (ha : Occupation a) (E : Finset (d → ℤ)) (i : E) {u v : ℝ}
    (h : ∀ t, a t ∈ Icc u v) : level ha E i ∈ Icc u v := by
  have hr := integral_rho ha E i
  have hA := integral_a_rho ha E i
  have hl := integral_mono (integrable_rho_mul ha E i (integrable_const u)) (integrable_rho_mul ha E i ha.integral)
    (fun t ↦ mul_le_mul_of_nonneg_right (h t).1 (rho_nonneg ha E i t))
  have hu := integral_mono (integrable_rho_mul ha E i ha.integral) (integrable_rho_mul ha E i (integrable_const v))
    (fun t ↦ mul_le_mul_of_nonneg_right (h t).2 (rho_nonneg ha E i t))
  rw [integral_const_mul, hr, mul_one, hA] at hl
  rw [integral_const_mul, hr, mul_one, hA] at hu
  exact ⟨hl, hu⟩

/-- The sum of the spectral densities resolves the finite lattice volume,
and hence the integral of every integrable symbol. -/
theorem sum_integral_rho (ha : Occupation a) (E : Finset (d → ℤ))
    {f : UnitAddTorus d → ℝ} (hf : Integrable f) :
    (∑ i : E, ∫ t, f t * rho ha E i t) = (E.card : ℝ) * ∫ t, f t := by
  rw [← integral_finsetSum _ (fun i _ ↦ integrable_rho_mul ha E i hf)]
  simp_rw [← Finset.mul_sum, rho, sum_density]
  rw [integral_mul_const, mul_comm]

end Lattice.WarmJensen
