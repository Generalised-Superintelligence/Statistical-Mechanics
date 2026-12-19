module

public import Lattice.SiteMask

@[expose] public section

noncomputable section

open scoped lp NNReal ENNReal InnerProductSpace Classical
open Filter

namespace Lattice.SiteMask

variable {ι κ : Type*}

/-- Every vector admits arbitrarily accurate finite support truncations. -/
theorem exists_finset_approx (x : Space ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ι, ‖x - mask (S : Set ι) x‖ < ε := by
  have h := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x
  rw [HasSum, Metric.tendsto_nhds] at h
  obtain ⟨S, hS⟩ := (h ε hε).exists
  refine ⟨S, ?_⟩
  rw [mask_finset_sum, ← dist_eq_norm, dist_comm]
  exact hS

/-- Agreement of masks on a finite set bounds their difference by the omitted tail. -/
theorem sub_le_tail (S T : Set ι) (F : Finset ι) (x : Space ι)
    (h : ∀ i ∈ F, i ∈ S ↔ i ∈ T) :
    ‖mask S x - mask T x‖ ≤ ‖x - mask (F : Set ι) x‖ := by
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro i
  simp only [lp.coeFn_sub, Pi.sub_apply, mask_apply, Finset.mem_coe]
  by_cases hf : i ∈ F
  · simp [hf, h i hf]
  · by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [hf, hs, ht]

/-- Pointwise eventual agreement implies strong convergence, for any filter. -/
theorem tendsto_mask (S : κ → Set ι) (T : Set ι) (l : Filter κ)
    (h : ∀ i, ∀ᶠ n in l, i ∈ S n ↔ i ∈ T) (x : Space ι) :
    Tendsto (fun n ↦ mask (S n) x) l (nhds (mask T x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨F, hF⟩ := exists_finset_approx x hε
  have he : ∀ᶠ n in l, ∀ i ∈ F, i ∈ S n ↔ i ∈ T :=
    F.eventually_all.mpr (fun i _ ↦ h i)
  filter_upwards [he] with n hn
  rw [dist_eq_norm]
  exact (sub_le_tail (S n) T F x hn).trans_lt hF

end Lattice.SiteMask
