module

public import Lattice.SiteMask

@[expose] public section

noncomputable section

open scoped lp NNReal ENNReal InnerProductSpace Classical

namespace Lattice.SiteMask

variable {ι : Type*}

def extend (S : Finset ι) (x : EuclideanSpace ℂ S) : Space ι :=
  ⟨fun i ↦ if h : i ∈ S then x ⟨i, h⟩ else 0,
    (memℓp_zero (S.finite_toSet.subset (by
      intro i hi
      by_contra hn
      change i ∉ S at hn
      exact hi (by simp [hn])))).of_exponent_ge zero_le⟩

@[simp] theorem extend_apply (S : Finset ι) (x : EuclideanSpace ℂ S) (i : ι) :
    extend S x i = if h : i ∈ S then x ⟨i, h⟩ else 0 := rfl

def linearEmbed (S : Finset ι) : EuclideanSpace ℂ S →ₗ[ℂ] Space ι where
  toFun := extend S
  map_add' x y := by
    apply Subtype.ext
    funext i
    change extend S (x + y) i = (extend S x + extend S y) i
    simp only [lp.coeFn_add, Pi.add_apply, extend_apply]
    split <;> simp
  map_smul' a x := by
    apply Subtype.ext
    funext i
    change extend S (a • x) i = (a • extend S x) i
    simp only [lp.coeFn_smul, Pi.smul_apply, extend_apply]
    split <;> simp

theorem extend_norm (S : Finset ι) (x : EuclideanSpace ℂ S) :
    ‖extend S x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (extend S x)
  rw [ENNReal.toReal_ofNat, Real.rpow_two] at h
  simp only [Real.rpow_two] at h
  rw [h, EuclideanSpace.norm_sq_eq]
  rw [tsum_eq_sum (s := S) (by intro i hi; simp [hi])]
  rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro i _
  simp [i.property]

/-- The zero extension of finite site data is an isometry into lattice ℓ². -/
def embed (S : Finset ι) : EuclideanSpace ℂ S →ₗᵢ[ℂ] Space ι where
  __ := linearEmbed S
  norm_map' := extend_norm S

@[simp] theorem embed_apply (S : Finset ι) (x : EuclideanSpace ℂ S) (i : ι) :
    embed S x i = if h : i ∈ S then x ⟨i, h⟩ else 0 := rfl

/-- Finite site coordinates embed as the standard lattice unit vectors. -/
theorem embed_basis (S : Finset ι) (i : S) :
    embed S (EuclideanSpace.basisFun S ℂ i) = lp.single 2 (i : ι) (1 : ℂ) := by
  apply Subtype.ext
  funext j
  change embed S (EuclideanSpace.basisFun S ℂ i) j =
    lp.single (E := fun _ : ι ↦ ℂ) 2 (i : ι) (1 : ℂ) j
  rw [embed_apply, EuclideanSpace.basisFun_apply, lp.single_apply]
  by_cases hj : j ∈ S
  · rw [dite_eq_left hj]
    change (PiLp.single (β := fun _ : S ↦ ℂ) 2 i (1 : ℂ)).ofLp ⟨j, hj⟩ = _
    rw [PiLp.single_apply]
    by_cases hji : j = (i : ι)
    · simp [hji]
    · have hsub : (⟨j, hj⟩ : S) ≠ i := fun h ↦ hji (congrArg Subtype.val h)
      simp [hsub, hji]
  · have hji : j ≠ (i : ι) := fun e ↦ hj (e ▸ i.property)
    simp [hj, hji]

/-- The adjoint of zero extension is restriction to the finite set. -/
theorem adjoint_apply (S : Finset ι) (x : Space ι) (i : S) :
    (embed S).toContinuousLinearMap.adjoint x i = x i := by
  rw [← EuclideanSpace.basisFun_inner S ℂ, ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ (embed S (EuclideanSpace.basisFun S ℂ i)) x = x i
  rw [embed_basis, lp.inner_single_left]
  simp [RCLike.inner_apply]

/-- The range projection of the isometry is exactly the support mask. -/
theorem range_projection (S : Finset ι) :
    (embed S).toContinuousLinearMap ∘L (embed S).toContinuousLinearMap.adjoint =
      mask (S : Set ι) := by
  ext x i
  change embed S ((embed S).toContinuousLinearMap.adjoint x) i = mask (S : Set ι) x i
  rw [embed_apply, mask_apply]
  by_cases hi : i ∈ S <;> simp [hi, adjoint_apply]

theorem adjoint_embed (S : Finset ι) :
    (embed S).toContinuousLinearMap.adjoint ∘L (embed S).toContinuousLinearMap = 1 := by
  ext x i
  change (embed S).toContinuousLinearMap.adjoint (embed S x) i = x i
  rw [adjoint_apply, embed_apply]
  simp [i.property]

/-- Matrix entries of a compressed operator are lattice point matrix entries. -/
theorem compression_entry (S : Finset ι) (T : Space ι →L[ℂ] Space ι) (i j : S) :
    inner ℂ (EuclideanSpace.basisFun S ℂ i)
      (((embed S).toContinuousLinearMap.adjoint ∘L T ∘L (embed S).toContinuousLinearMap)
        (EuclideanSpace.basisFun S ℂ j)) =
      inner ℂ (lp.single 2 (i : ι) (1 : ℂ)) (T (lp.single 2 (j : ι) (1 : ℂ))) := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ (embed S (EuclideanSpace.basisFun S ℂ i))
      (T (embed S (EuclideanSpace.basisFun S ℂ j))) = _
  rw [embed_basis, embed_basis]

end Lattice.SiteMask
