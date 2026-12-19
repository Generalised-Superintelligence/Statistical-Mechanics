module

public import Lattice.ColdMeanWeight

/-!
# Permutation averaging of the closed-walk measure
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Topology Filter
open scoped Classical BigOperators
namespace Lattice.WarmWalkAverage

variable {ι G : Type*} [Fintype ι] [AddCommGroup G]

def closedWeight (c : G → ℂ) (z : ι → G) : ℂ :=
  if (∑ i, z i) = 0 then ColdWalk.mass c z else 0

def permute (σ : Equiv.Perm ι) : (ι → G) ≃ (ι → G) where
  toFun z := z ∘ σ
  invFun z := z ∘ σ.symm
  left_inv z := by funext i; simp
  right_inv z := by funext i; simp

theorem closedWeight_permute (c : G → ℂ) (σ : Equiv.Perm ι) (z : ι → G) :
    closedWeight c (permute σ z) = closedWeight c z := by
  have e := Equiv.sum_comp σ z
  have f := Equiv.prod_comp σ (fun i => c (z i))
  have h1 : (∑ i, permute σ z i) = ∑ i, z i := e
  have h2 : ColdWalk.mass c (permute σ z) = ColdWalk.mass c z := f
  simp only [closedWeight,h1,h2]

/-- Absolute summability with any observable dominated by the walk length. -/
theorem weighted_summable {c : G → ℂ} {w : G → ℝ}
    (hw : ∀ g, 0 ≤ w g) (hc : Summable (fun g => (1+w g)*‖c g‖))
    {K : ℝ} (hK : 0 ≤ K) {F : (ι → G) → ℂ}
    (hF : ∀ z, ‖F z‖ ≤ K*∑ i, w (z i)) :
    Summable (fun z => closedWeight c z*F z) := by
  refine ((ColdMean.mass_moment (ι := ι) hw hc).mul_left K).of_norm_bounded (fun z => ?_)
  rw [norm_mul, closedWeight]
  split
  · exact (mul_le_mul_of_nonneg_left (hF z) (norm_nonneg _)).trans_eq (by ring)
  · simp only [norm_zero,zero_mul]
    exact mul_nonneg hK (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun i _ => hw (z i))))

theorem tsum_permute (c : G → ℂ) (σ : Equiv.Perm ι) (F : (ι → G) → ℂ) :
    (∑' z, closedWeight c z*F (permute σ z)) = ∑' z, closedWeight c z*F z := by
  simpa only [Function.comp_apply,closedWeight_permute] using
    (permute σ).tsum_eq (fun z => closedWeight c z * F z)

theorem tsum_average (c : G → ℂ) (F : (ι → G) → ℂ)
    (hF : Summable (fun z => closedWeight c z*F z)) :
    (∑' z, closedWeight c z*F z) =
     ∑' z, closedWeight c z*((Fintype.card (Equiv.Perm ι):ℂ)⁻¹ *
        ∑ σ : Equiv.Perm ι, F (permute σ z)) := by
  have hs (σ : Equiv.Perm ι) : Summable (fun z => closedWeight c z*F (permute σ z)) := by
    refine ((permute σ).summable_iff.mpr hF).congr (fun z => ?_)
    change closedWeight c (permute σ z)*F (permute σ z) = _
    rw [closedWeight_permute]
  have hp : (Fintype.card (Equiv.Perm ι):ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm ι)).ne'
  calc
    _ = (Fintype.card (Equiv.Perm ι):ℂ)⁻¹ *
        ∑ _σ : Equiv.Perm ι, ∑' z, closedWeight c z*F z := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      field_simp
    _ = (Fintype.card (Equiv.Perm ι):ℂ)⁻¹ *
        ∑ σ : Equiv.Perm ι, ∑' z, closedWeight c z*F (permute σ z) := by
      simp only [tsum_permute]
    _ = ∑' z, (Fintype.card (Equiv.Perm ι):ℂ)⁻¹ *
        ∑ σ : Equiv.Perm ι, closedWeight c z*F (permute σ z) := by
      rw [← Summable.tsum_finsetSum (fun σ _ => hs σ), tsum_mul_left]
    _ = _ := by
      apply tsum_congr
      intro z
      rw [← Finset.mul_sum]
      ring

end Lattice.WarmWalkAverage
