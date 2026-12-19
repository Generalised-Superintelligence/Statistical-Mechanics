module
public import Lattice.WarmWalkAverageSymmetry

@[expose] public section
noncomputable section
open scoped Classical
namespace Lattice.WarmWalkAverage

variable {ι G : Type*} [Fintype ι] [AddCommGroup G]

def average (F : (ι → G) → ℂ) (z : ι → G) : ℂ :=
  (Fintype.card (Equiv.Perm ι):ℂ)⁻¹ * ∑ σ : Equiv.Perm ι, F (permute σ z)

theorem average_summable {c : G → ℂ} {F : (ι → G) → ℂ}
    (hs : Summable (fun z => closedWeight c z*F z)) :
    Summable (fun z => closedWeight c z*average F z) := by
  have H (σ : Equiv.Perm ι) : Summable (fun z => closedWeight c z*F (permute σ z)) := by
    refine ((permute σ).summable_iff.mpr hs).congr (fun z => ?_)
    change closedWeight c (permute σ z)*F (permute σ z) = _
    rw [closedWeight_permute]
  have hs' (T : Finset (Equiv.Perm ι)) :
      Summable (fun z => ∑ σ ∈ T, closedWeight c z*F (permute σ z)) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      simpa only [Finset.sum_insert hi] using (H i).add ih
  refine ((hs' Finset.univ).mul_left
    (Fintype.card (Equiv.Perm ι):ℂ)⁻¹).congr (fun z => ?_)
  rw [average,← Finset.mul_sum]
  ring

/-- Average each observable under the permutation action and then use
the finite identity inside the absolutely convergent walk series. -/
theorem average_identity {J : Type*} (K : Finset J) (r : J → ℂ)
    (c : G → ℂ) (F : (ι → G) → ℂ) (W : J → (ι → G) → ℂ)
    (hF : Summable (fun z => closedWeight c z*F z))
    (hW : ∀ k ∈ K, Summable (fun z => closedWeight c z*W k z))
    (h : ∀ z : ι → G, (∑ i, z i) = 0 →
      (∑ σ : Equiv.Perm ι, F (permute σ z)) =
        ∑ k ∈ K, r k * (∑ σ : Equiv.Perm ι, W k (permute σ z))) :
    (∑' z, closedWeight c z*F z) =
      ∑ k ∈ K, r k * ∑' z, closedWeight c z*W k z := by
  have pointwise (z : ι → G) :
      closedWeight c z*average F z =
        ∑ k ∈ K, r k*(closedWeight c z*average (W k) z) := by
    by_cases hz : (∑ i, z i) = 0
    · simp only [average,h z hz,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    · simp only [closedWeight,ite_eq_right hz,zero_mul,mul_zero,Finset.sum_const_zero]
  calc
    _ = ∑' z, closedWeight c z*average F z := tsum_average c F hF
    _ = ∑' z, ∑ k ∈ K, r k*(closedWeight c z*average (W k) z) :=
      tsum_congr pointwise
    _ = ∑ k ∈ K, r k*(∑' z, closedWeight c z*average (W k) z) := by
      rw [Summable.tsum_finsetSum (fun k hk => (average_summable (hW k hk)).mul_left _)]
      simp only [tsum_mul_left]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      have eq : (∑' z, closedWeight c z*average (W k) z) =
        ∑' z, closedWeight c z*W k z := (tsum_average c (W k) (hW k hk)).symm
      rw [eq]

end Lattice.WarmWalkAverage
