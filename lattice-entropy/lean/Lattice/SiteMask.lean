module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

noncomputable section

open scoped lp NNReal ENNReal InnerProductSpace Classical

namespace Lattice.SiteMask

variable {ι : Type*}

abbrev Space (ι : Type*) := ℓ²(ι, ℂ)

def cut (S : Set ι) (x : Space ι) : Space ι :=
  ⟨fun i ↦ if i ∈ S then x i else 0, (lp.memℓp x).mono' (fun i ↦ by split <;> simp)⟩

private theorem cut_apply (S : Set ι) (x : Space ι) (i : ι) :
    cut S x i = if i ∈ S then x i else 0 := rfl

private theorem cut_norm (S : Set ι) (x : Space ι) : ‖cut S x‖ ≤ ‖x‖ := by
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro i
  rw [cut_apply]
  split <;> simp

def linearMask (S : Set ι) : Space ι →ₗ[ℂ] Space ι where
  toFun := cut S
  map_add' x y := by
    apply Subtype.ext
    funext i
    change cut S (x + y) i = (cut S x + cut S y) i
    rw [lp.coeFn_add, Pi.add_apply, cut_apply, cut_apply, cut_apply]
    split <;> simp
  map_smul' a x := by
    apply Subtype.ext
    funext i
    change cut S (a • x) i = (a • cut S x) i
    rw [lp.coeFn_smul, Pi.smul_apply, cut_apply, cut_apply]
    split <;> simp

/-- Orthogonal support projection onto a set of sites. -/
def mask (S : Set ι) : Space ι →L[ℂ] Space ι :=
  (linearMask S).mkContinuous 1 (by intro x; simpa [linearMask] using cut_norm S x)

@[simp] theorem mask_apply (S : Set ι) (x : Space ι) (i : ι) :
    mask S x i = if i ∈ S then x i else 0 := rfl

theorem contract (S : Set ι) (x : Space ι) : ‖mask S x‖ ≤ ‖x‖ := cut_norm S x

theorem norm_mask_le (S : Set ι) : ‖mask S‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x ↦ by simpa using contract S x)

theorem selfAdjoint (S : Set ι) : IsSelfAdjoint (mask S) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  funext i
  change inner ℂ (mask S x i) (y i) = inner ℂ (x i) (mask S y i)
  rw [mask_apply, mask_apply]
  split <;> simp

theorem mask_comp (S T : Set ι) : mask S ∘L mask T = mask (S ∩ T) := by
  ext x i
  simp only [ContinuousLinearMap.comp_apply, mask_apply, Set.mem_inter_iff]
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [hs, ht]

theorem square (S : Set ι) : mask S * mask S = mask S := by
  change mask S ∘L mask S = mask S
  rw [mask_comp, Set.inter_self]

@[simp] theorem mask_empty : mask (∅ : Set ι) = 0 := by
  ext x i
  simp

@[simp] theorem mask_univ : mask (Set.univ : Set ι) = 1 := by
  ext x i
  simp

theorem mask_compl (S : Set ι) : mask Sᶜ = 1 - mask S := by
  ext x i
  by_cases hi : i ∈ S <;> simp [hi]

theorem mask_finset_sum (S : Finset ι) (x : Space ι) :
    mask (S : Set ι) x = ∑ i ∈ S, lp.single 2 i (x i) := by
  apply Subtype.ext
  funext i
  change mask (S : Set ι) x i = (∑ j ∈ S, lp.single 2 j (x j)) i
  rw [mask_apply, lp.coeFn_sum]
  simp only [lp.coeFn_single, Finset.sum_apply]
  rw [Finset.sum_pi_single]
  simp

end Lattice.SiteMask
