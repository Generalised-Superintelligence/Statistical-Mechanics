module

public import Lattice.SitePowerAlgebra

@[expose] public section

noncomputable section

open scoped lp InnerProductSpace Classical

namespace Lattice.SitePower

open SiteMask InnerProductSpace

variable {ι : Type*}

abbrev FiniteSpace (S : Finset ι) := EuclideanSpace ℂ S

abbrev lift (S : Finset ι) : FiniteSpace S →L[ℂ] Space ι := (embed S).toContinuousLinearMap

abbrev lower (S : Finset ι) : Space ι →L[ℂ] FiniteSpace S := (lift S).adjoint

/-- Finite site compression of a bounded operator. -/
def compression (M : Space ι →L[ℂ] Space ι) (S : Finset ι) : FiniteSpace S →L[ℂ] FiniteSpace S :=
  lower S ∘L M ∘L lift S

def compressionMatrix (M : Space ι →L[ℂ] Space ι) (S : Finset ι) : Matrix S S ℂ :=
  fun i j ↦ inner ℂ (point (i : ι)) (M (point (j : ι)))

theorem compression_toMatrix (M : Space ι →L[ℂ] Space ι) (S : Finset ι) :
    LinearMap.toMatrix (EuclideanSpace.basisFun S ℂ).toBasis (EuclideanSpace.basisFun S ℂ).toBasis
      (compression M S).toLinearMap = compressionMatrix M S := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  change ((compression M S) (EuclideanSpace.basisFun S ℂ j)) i = _
  rw [← EuclideanSpace.basisFun_inner S ℂ]
  exact compression_entry S M i j

theorem trace_compression (M : Space ι →L[ℂ] Space ι) (S : Finset ι) (n : ℕ) :
    tr (compression M S ^ n) = Matrix.trace (compressionMatrix M S ^ n) := by
  rw [tr, LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun S ℂ).toBasis,
    ContinuousLinearMap.toLinearMap_pow, ← LinearMap.toMatrix_pow, compression_toMatrix]

theorem point_inner (x : ι) (v : Space ι) : inner ℂ (point x) v = v x := by
  rw [point, lp.inner_single_left]
  simp [RCLike.inner_apply]

theorem mask_insert (A : Set ι) (x : ι) (hx : x ∉ A) :
    mask (insert x A) = mask A + rankOne ℂ (point x) (point x) := by
  ext v i
  change mask (insert x A) v i = (mask A v + rankOne ℂ (point x) (point x) v) i
  rw [lp.coeFn_add, Pi.add_apply, rankOne_apply, point_inner, lp.coeFn_smul, Pi.smul_apply]
  simp only [mask_apply, Set.mem_insert_iff, point, lp.single_apply]
  by_cases h : i = x
  · subst i
    simp [hx]
  · simp [h]

theorem lower_mask_of_subset {A B : Finset ι} (h : A ⊆ B) :
    lower A ∘L mask (B : Set ι) = lower A := by
  ext v i
  change lower A (mask (B : Set ι) v) i = lower A v i
  rw [adjoint_apply, adjoint_apply, mask_apply]
  simp [h i.property]

theorem mask_lift (A : Finset ι) : mask (A : Set ι) ∘L lift A = lift A := by
  ext v i
  change mask (A : Set ι) (embed A v) i = embed A v i
  rw [mask_apply, embed_apply]
  split <;> simp_all

/-- Compression with a mask on the input, all inside the ambient finite
space. -/
def maskedCompression (M : Space ι →L[ℂ] Space ι) (B : Finset ι) (A : Set ι) :
    FiniteSpace B →L[ℂ] FiniteSpace B := lower B ∘L M ∘L mask A ∘L lift B

theorem maskedCompression_self (M : Space ι →L[ℂ] Space ι) (B : Finset ι) :
    maskedCompression M B (B : Set ι) = compression M B := by
  rw [maskedCompression, mask_lift, compression]

theorem maskedCompression_intertwine (M : Space ι →L[ℂ] Space ι)
    (B : Finset ι) (A : Set ι) (h : A ⊆ (B : Set ι)) (v : Space ι) :
    maskedCompression M B A (lower B v) = lower B ((M * mask A) v) := by
  have hB : lift B (lower B v) = mask (B : Set ι) v :=
    DFunLike.congr_fun (range_projection B) v
  have hA : mask A (mask (B : Set ι) v) = mask A v := by
    change (mask A ∘L mask (B : Set ι)) v = mask A v
    rw [mask_comp, Set.inter_eq_left.mpr h]
  change lower B (M (mask A (lift B (lower B v)))) = lower B (M (mask A v))
  rw [hB, hA]

theorem pow_intertwine {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℂ E] [NormedSpace ℂ F] (X : E →L[ℂ] E) (Y : F →L[ℂ] F)
    (L : F →L[ℂ] E) (h : ∀ w, X (L w) = L (Y w)) (n : ℕ) (v : F) :
    (X ^ n) (L v) = L ((Y ^ n) v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ', mul_apply_eq_comp]
    rw [ih, h]

theorem maskedCompression_pow (M : Space ι →L[ℂ] Space ι)
    (B : Finset ι) (A : Set ι) (h : A ⊆ (B : Set ι)) (n : ℕ) (v : Space ι) :
    (maskedCompression M B A ^ n) (lower B v) = lower B (((M * mask A) ^ n) v) :=
  pow_intertwine _ _ _ (maskedCompression_intertwine M B A h) n v

/-- Positive-power traces agree with the masked operator in a larger
ambient finite set. -/
theorem tr_maskedCompression (M : Space ι →L[ℂ] Space ι) {A B : Finset ι}
    (h : A ⊆ B) (n : ℕ) :
    tr (compression M A ^ (n + 1)) = tr (maskedCompression M B (A : Set ι) ^ (n + 1)) := by
  let T := lower B ∘L M ∘L lift A
  let U := lower A ∘L lift B
  have hA : U ∘L T = compression M A := by
    change (lower A ∘L lift B) ∘L lower B ∘L M ∘L lift A = lower A ∘L M ∘L lift A
    rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (lift B), range_projection,
      ← ContinuousLinearMap.comp_assoc (lower A), lower_mask_of_subset h]
  have hB : T ∘L U = maskedCompression M B (A : Set ι) := by
    change (lower B ∘L M ∘L lift A) ∘L lower A ∘L lift B = lower B ∘L M ∘L mask (A : Set ι) ∘L lift B
    simp only [ContinuousLinearMap.comp_assoc]
    rw [← ContinuousLinearMap.comp_assoc (lift A), range_projection]
  rw [← hA, ← hB]
  exact tr_rect_pow T U n

theorem insertion_rankOne (M : Space ι →L[ℂ] Space ι) (A : Finset ι)
    (x : ι) (hx : x ∉ A) :
    let B := insert x A
    let b := EuclideanSpace.basisFun B ℂ ⟨x, Finset.mem_insert_self x A⟩
    compression M B - maskedCompression M B (A : Set ι) = compression M B * rankOne ℂ b b := by
  dsimp only
  let B := insert x A
  let i : B := ⟨x, Finset.mem_insert_self x A⟩
  let b := EuclideanSpace.basisFun B ℂ i
  change compression M B - maskedCompression M B (A : Set ι) = compression M B * rankOne ℂ b b
  have hb : lift B b = point x := embed_basis B i
  have he : mask (B : Set ι) = mask (A : Set ι) + rankOne ℂ (point x) (point x) := by
    rw [show (B : Set ι) = insert x (A : Set ι) from Finset.coe_insert x A]
    exact mask_insert (A : Set ι) x hx
  apply ContinuousLinearMap.ext
  intro v
  change lower B (M (lift B v)) - lower B (M (mask (A : Set ι) (lift B v))) =
    lower B (M (lift B ((rankOne ℂ b b) v)))
  rw [← map_sub, ← map_sub]
  have hm : lift B v - mask (A : Set ι) (lift B v) = rankOne ℂ (point x) (point x) (lift B v) := by
    have hm := DFunLike.congr_fun he (lift B v)
    change (mask (B : Set ι) ∘L lift B) v = _ at hm
    rw [mask_lift, add_apply] at hm
    exact sub_eq_iff_eq_add.mpr (hm.trans (add_comm _ _))
  simp only [hm, rankOne_apply, point_inner, map_smul, hb]
  change embed B v x • lower B (M (point x)) = inner ℂ b v • lower B (M (point x))
  rw [show inner ℂ b v = v i from EuclideanSpace.basisFun_inner B ℂ v i, embed_apply]
  simp [B, i]

theorem trace_insertion (M : Space ι →L[ℂ] Space ι) (A : Finset ι) (x : ι)
    (hx : x ∉ A) (n : ℕ) :
    tr (compression M (insert x A) ^ n) - tr (compression M A ^ n) = moment M (A : Set ι) x n := by
  cases n with
  | zero =>
    simp [moment_zero, tr, LinearMap.trace_one, Module.finrank_eq_card_basis (EuclideanSpace.basisFun _ ℂ).toBasis,
      Finset.card_insert_of_notMem hx]
  | succ n =>
    let B := insert x A
    let i : B := ⟨x, Finset.mem_insert_self x A⟩
    let b := EuclideanSpace.basisFun B ℂ i
    let X := compression M B
    let Y := maskedCompression M B (A : Set ι)
    have hA : A ⊆ B := Finset.subset_insert x A
    have hi : (A : Set ι) ⊆ (B : Set ι) := Finset.coe_subset.mpr hA
    have hb : lift B b = point x := embed_basis B i
    have hX : X = maskedCompression M B (B : Set ι) := (maskedCompression_self M B).symm
    change tr (X ^ (n + 1)) - tr (compression M A ^ (n + 1)) = _
    rw [tr_maskedCompression M hA, tr_pow_diff_rankOne X Y X b (insertion_rankOne M A x hx),
      moment_pos _ _ _ (Nat.succ_ne_zero n)]
    apply Finset.sum_congr rfl
    intro j hj
    change inner ℂ b ((Y ^ (n + 1 - 1 - j)) ((X ^ j) (X b))) = _
    have hXb : X b = lower B (M (point x)) := by
      change lower B (M (lift B b)) = _
      rw [hb]
    rw [hXb, hX, maskedCompression_pow M B (B : Set ι) (Set.Subset.refl _) j,
      maskedCompression_pow M B (A : Set ι) hi]
    change inner ℂ b (lower B (((M * mask (A : Set ι)) ^ (n + 1 - 1 - j))
      (((M * mask (B : Set ι)) ^ j) (M (point x))))) = _
    rw [ContinuousLinearMap.adjoint_inner_right, hb]
    rw [show (B : Set ι) = insert x (A : Set ι) from Finset.coe_insert x A]
    rfl

/-- Exact finite compression matrix trace increment for every power test. -/
theorem matrix_trace_insertion (M : Space ι →L[ℂ] Space ι) (A : Finset ι) (x : ι)
    (hx : x ∉ A) (n : ℕ) :
    Matrix.trace (compressionMatrix M (insert x A) ^ n) - Matrix.trace (compressionMatrix M A ^ n) =
      moment M (A : Set ι) x n := by
  rw [← trace_compression, ← trace_compression]
  exact trace_insertion M A x hx n

end Lattice.SitePower
