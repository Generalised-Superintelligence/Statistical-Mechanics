module

public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Quadratic forms on eigenspaces and principal coordinate subspaces

The strict spectral cutoff is counted with multiplicity. We retain the
quadratic-form description so that the insertion proof also works at a
threshold equal to an eigenvalue.
-/

@[expose] public section
noncomputable section
open Matrix Set Function WithLp InnerProductSpace
open scoped ComplexConjugate InnerProductSpace Classical
namespace Lattice.InsertionSpectrum

variable {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]
variable [DecidableEq ι] [DecidableEq κ]

def form (A : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) : ℝ :=
  (⟪x, A.toEuclideanLin x⟫_ℂ).re

private theorem orthonormal_form {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {b : η → H}
    (h : Orthonormal ℂ b) (c : η → ℂ) (w : η → ℝ) :
    (⟪∑ i, c i • b i, ∑ i, (c i * (w i : ℂ)) • b i⟫_ℂ).re =
      ∑ i, ‖c i‖^2 * w i := by
  rw [h.inner_sum c (fun i => c i * (w i : ℂ)), Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,RCLike.conj_mul,← RCLike.ofReal_pow]
  change (Complex.ofReal (‖c i‖^2)* (w i : ℂ)).re = _
  rw [← Complex.ofReal_mul,Complex.ofReal_re]

private theorem orthonormal_norm {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {b : η → H}
    (h : Orthonormal ℂ b) (c : η → ℂ) :
    ‖∑ i, c i • b i‖^2 = ∑ i, ‖c i‖^2 := by
  have w := orthonormal_form h c (fun _ => 1)
  simp only [Complex.ofReal_one,mul_one] at w
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm.trans w

variable {A : Matrix ι ι ℂ}

private theorem spectral_action (hA : A.IsHermitian) (i : ι) :
    A.toEuclideanLin (hA.eigenvectorBasis i) =
      (hA.eigenvalues i : ℂ) • hA.eigenvectorBasis i := by
  rw [Matrix.toLpLin_apply]
  change WithLp.toLp 2 (A *ᵥ ⇑(hA.eigenvectorBasis i)) = _
  rw [hA.mulVec_eigenvectorBasis,WithLp.toLp_smul,WithLp.toLp_ofLp,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

theorem spectral_form (hA : A.IsHermitian) (j : η → ι)
    (hj : Injective j) (c : η → ℂ) :
    form A (∑ i, c i • hA.eigenvectorBasis (j i)) =
      ∑ i, ‖c i‖^2 * hA.eigenvalues (j i) := by
  have o := hA.eigenvectorBasis.orthonormal.comp j hj
  have s : A.toEuclideanLin (∑ i, c i • hA.eigenvectorBasis (j i)) =
      ∑ i, (c i*(hA.eigenvalues (j i) : ℂ)) • hA.eigenvectorBasis (j i) := by
    simp only [map_sum,map_smul,spectral_action hA,smul_smul]
  rw [form,s]
  exact orthonormal_form o c (hA.eigenvalues ∘ j)

theorem spectral_norm (hA : A.IsHermitian) (j : η → ι)
    (hj : Injective j) (c : η → ℂ) :
    ‖∑ i, c i • hA.eigenvectorBasis (j i)‖^2 =
      ∑ i, ‖c i‖^2 :=
  orthonormal_norm (hA.eigenvectorBasis.orthonormal.comp j hj) c

/-- Every nonzero combination of eigenvectors strictly above the threshold
has Rayleigh quotient strictly above it. -/
theorem strict_lower (hA : A.IsHermitian) (j : η → ι)
    (hj : Injective j) {t : ℝ} (h : ∀ i, t < hA.eigenvalues (j i))
    (c : η → ℂ) (i : η) (hi : c i ≠ 0) :
    t * ‖∑ k, c k • hA.eigenvectorBasis (j k)‖^2 <
      form A (∑ k, c k • hA.eigenvectorBasis (j k)) := by
  rw [spectral_norm hA j hj,spectral_form hA j hj,mul_comm t,Finset.sum_mul]
  exact Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (h k).le (sq_nonneg _))
    ⟨i,Finset.mem_univ i,mul_lt_mul_of_pos_left (h i) (sq_pos_of_pos (norm_pos_iff.mpr hi))⟩

/-- The complementary spectral subspace has Rayleigh quotient at most the
threshold. This includes the eigenspace at equality. -/
theorem nonpositive_upper (hA : A.IsHermitian) (t : ℝ)
    (x : EuclideanSpace ℂ ι)
    (hx : ∀ i, t < hA.eigenvalues i → ⟪hA.eigenvectorBasis i,x⟫_ℂ = 0) :
    form A x ≤ t*‖x‖^2 := by
  let c : ι → ℂ := fun i => (hA.eigenvectorBasis.repr x).ofLp i
  have e : ∑ i, c i • hA.eigenvectorBasis i = x := hA.eigenvectorBasis.sum_repr x
  have f := spectral_form hA (id : ι → ι) injective_id c
  have n := spectral_norm hA (id : ι → ι) injective_id c
  simp only [id_eq] at f n
  rw [← e,f,n,mul_comm t,Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => ?_)
  by_cases k : t < hA.eigenvalues i
  · have z : c i = 0 := (hA.eigenvectorBasis.repr_apply_apply x i).trans (hx i k)
    simp [z]
  · exact mul_le_mul_of_nonneg_left (le_of_not_gt k) (sq_nonneg _)

def inclusion (e : κ ↪ ι) : Matrix ι κ ℂ :=
  fun i j => if i = e j then 1 else 0

omit [Fintype κ] [Fintype η] [DecidableEq κ] in
private theorem left_product (e : κ ↪ ι) (B : Matrix ι η ℂ) :
    (inclusion e)ᴴ * B = B.submatrix e id := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,inclusion,Matrix.submatrix_apply,id_eq]
  have q (k : ι) : star (if k=e i then (1:ℂ) else 0) = (if k=e i then 1 else 0) := by
    split_ifs <;> simp
  simp_rw [q,ite_mul,one_mul,zero_mul]
  simp

omit [Fintype κ] [Fintype η] [DecidableEq κ] in
private theorem right_product (e : κ ↪ ι) (B : Matrix η ι ℂ) :
    B * inclusion e = B.submatrix id e := by
  ext i j
  simp only [Matrix.mul_apply,inclusion,Matrix.submatrix_apply,id_eq,
    mul_ite,mul_one,mul_zero]
  simp

omit [Fintype κ] [DecidableEq κ] in
theorem compression (e : κ ↪ ι) (A : Matrix ι ι ℂ) :
    (inclusion e)ᴴ * A * inclusion e = A.submatrix e e := by
  rw [left_product,right_product]
  rfl

omit [Fintype κ] in
theorem isometry_matrix (e : κ ↪ ι) : (inclusion e)ᴴ * inclusion e = 1 := by
  rw [left_product]
  ext i j
  simp [inclusion,Matrix.one_apply,e.injective.eq_iff]

def embed (e : κ ↪ ι) : EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ ι :=
  (inclusion e).toEuclideanLin

def restrict (e : κ ↪ ι) : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ :=
  (inclusion e)ᴴ.toEuclideanLin

omit [Fintype ι] in
theorem embed_at (e : κ ↪ ι) (x : EuclideanSpace ℂ κ) (i : κ) :
    (embed e x).ofLp (e i) = x.ofLp i := by
  rw [embed,Matrix.toLpLin_apply,WithLp.ofLp_toLp]
  change ∑ j, (if e i = e j then 1 else 0) * x.ofLp j = x.ofLp i
  simp [e.injective.eq_iff,ite_mul]

omit [Fintype ι] in
theorem embed_outside (e : κ ↪ ι) (x : EuclideanSpace ℂ κ) (i : ι)
    (hi : i ∉ Set.range e) : (embed e x).ofLp i = 0 := by
  rw [embed,Matrix.toLpLin_apply,WithLp.ofLp_toLp]
  change ∑ j, (if i = e j then 1 else 0) * x.ofLp j = 0
  have h (j : κ) : i ≠ e j := fun q => hi ⟨j,q.symm⟩
  simp [h]

omit [Fintype κ] [DecidableEq κ] in
theorem restrict_at (e : κ ↪ ι) (x : EuclideanSpace ℂ ι) (i : κ) :
    (restrict e x).ofLp i = x.ofLp (e i) := by
  rw [restrict,Matrix.toLpLin_apply,WithLp.ofLp_toLp]
  change ∑ j, star (if j = e i then (1:ℂ) else 0) * x.ofLp j = x.ofLp (e i)
  have q (k : ι) : star (if k=e i then (1:ℂ) else 0) = (if k=e i then 1 else 0) := by
    split_ifs <;> simp
  simp_rw [q,ite_mul,one_mul,zero_mul]
  simp

theorem recover (e : κ ↪ ι) (x : EuclideanSpace ℂ ι)
    (hx : ∀ i, i ∉ Set.range e → x.ofLp i = 0) :
    embed e (restrict e x) = x := by
  apply WithLp.ofLp_injective
  funext i
  by_cases h : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := h
    rw [embed_at,restrict_at]
  · rw [embed_outside _ _ _ h,hx i h]

theorem form_embed (e : κ ↪ ι) (A : Matrix ι ι ℂ) (x : EuclideanSpace ℂ κ) :
    form A (embed e x) = form (A.submatrix e e) x := by
  rw [form,form,embed,← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have q : ((inclusion e)ᴴ).toEuclideanLin
      (A.toEuclideanLin ((inclusion e).toEuclideanLin x)) =
        (A.submatrix e e).toEuclideanLin x := by
    rw [← LinearMap.comp_apply A.toEuclideanLin,← Matrix.toLpLin_mul,
      ← LinearMap.comp_apply,← Matrix.toLpLin_mul,← Matrix.mul_assoc,compression]
  rw [q]

theorem norm_embed (e : κ ↪ ι) (x : EuclideanSpace ℂ κ) :
    ‖embed e x‖^2 = ‖x‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ),
    embed,← LinearMap.adjoint_inner_right,← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← LinearMap.comp_apply,← Matrix.toLpLin_mul,isometry_matrix,Matrix.toLpLin_one]
  rfl

end Lattice.InsertionSpectrum
