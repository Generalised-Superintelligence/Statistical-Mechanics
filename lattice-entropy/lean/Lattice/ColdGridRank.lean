module

public import Lattice.ColdGridRankCore

@[expose] public section

noncomputable section
open scoped Classical Pointwise InnerProductSpace ComplexConjugate BigOperators
open ContinuousLinearMap InnerProductSpace
open Lattice.ColdRank Lattice.Crystal Lattice.Rescale
open Lattice.LatticeFourier (Torus basis)
open Lattice.Atoms (region)

namespace Lattice.ColdGridRank

universe u
variable {d : Type u} [Fintype d] {r : ℝ} {D : Set (d → ℝ)} {N : ℕ}
variable (b : d → ℝ) (p : 0 < r) (bnd : Bornology.IsBounded D)
variable {L C : ℝ} {V : (d → ℤ) → Finset (d → ℤ)}

theorem residue_card_pos (hN : 0 < N) : 0 < Fintype.card (d → Fin N) := by
  rw [ColdGrid.cardinal]
  exact pow_pos hN _

def sampleCoeff (L : ℝ) (V : (d → ℤ) → Finset (d → ℤ)) (N : ℕ) (θ : d → ℝ) :
    (d → Fin N) × Index V → ℂ := averageCoeff (fun v ↦ diff b p bnd L V θ (ColdGrid.offset v θ))

def refinedCoeff (L : ℝ) (V : (d → ℤ) → Finset (d → ℤ)) (N : ℕ) (θ φ : d → ℝ) :
    (d → Fin N) × Index V → ℂ :=
  averageCoeff (fun v ↦ diff b p bnd L V (ColdGrid.offset v θ) (ColdGrid.offset v φ))

theorem sample_refined_expansion (h : ColdSurface.Cover bnd L V C) (hN : 0 < N) {θ : d → ℝ}
    (hθ : θ ∈ unitCell) :
    Summable (fun q ↦ ‖sampleCoeff b p bnd L V N θ q‖) ∧
    (∑' q, ‖sampleCoeff b p bnd L V N θ q‖) =
      (Fintype.card (d → Fin N) : ℝ)⁻¹ * ∑ v : d → Fin N, ∑' z, ‖diff b p bnd L V θ (ColdGrid.offset v θ) z‖ ∧
    HasSum (fun q : (d → Fin N) × Index V ↦ sampleCoeff b p bnd L V N θ q •
      rankOne ℂ (basis d (xsite q.2)) (basis d (ysite q.2)))
      (ColdSurface.sample b p bnd L θ - ColdRefine.refined b p bnd L N θ) := by
  have h0 := averaged_difference b p bnd h (fun _ : d → Fin N ↦ θ) (fun v ↦ ColdGrid.offset v θ)
    (fun _ ↦ hθ) (fun v ↦ ColdGrid.offset_mem hN v hθ)
  refine ⟨h0.1, h0.2.1, ?_⟩
  have hs := h0.2.2
  have hK : (Fintype.card (d → Fin N) : ℂ) ≠ 0 := by exact_mod_cast (residue_card_pos (d := d) hN).ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, smul_sub,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hK, one_smul] at hs
  exact hs

/-- Explicit rank-one coefficients of the difference between two refined
samples, both using the same exceptional set cover. -/
theorem refined_refined_expansion (h : ColdSurface.Cover bnd L V C) (hN : 0 < N) {θ φ : d → ℝ}
    (hθ : θ ∈ unitCell) (hφ : φ ∈ unitCell) :
    Summable (fun q ↦ ‖refinedCoeff b p bnd L V N θ φ q‖) ∧
    (∑' q, ‖refinedCoeff b p bnd L V N θ φ q‖) =
      (Fintype.card (d → Fin N) : ℝ)⁻¹ * ∑ v : d → Fin N, ∑' z,
        ‖diff b p bnd L V (ColdGrid.offset v θ) (ColdGrid.offset v φ) z‖ ∧
    HasSum (fun q : (d → Fin N) × Index V ↦ refinedCoeff b p bnd L V N θ φ q •
      rankOne ℂ (basis d (xsite q.2)) (basis d (ysite q.2)))
      (ColdRefine.refined b p bnd L N θ - ColdRefine.refined b p bnd L N φ) := by
  have h0 := averaged_difference b p bnd h (fun v : d → Fin N ↦ ColdGrid.offset v θ)
    (fun v ↦ ColdGrid.offset v φ) (fun v ↦ ColdGrid.offset_mem hN v hθ) (fun v ↦ ColdGrid.offset_mem hN v hφ)
  refine ⟨h0.1, h0.2.1, ?_⟩
  have hs := h0.2.2
  rw [Finset.sum_sub_distrib, smul_sub] at hs
  exact hs

/-- A single sample and its refined residue average differ by a uniformly
bounded surface-order rank-one expansion, at every refinement level. -/
theorem sample_refined_rank (smooth : Continuum.GraphWindow.Smooth (region D)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ L : ℝ, 1 ≤ L → ∀ N : ℕ, 0 < N → ∀ θ ∈ unitCell,
      ∃ (ι : Type u) (x y : ι → (d → ℤ)) (c : ι → ℂ),
        Summable (fun i ↦ ‖c i‖) ∧ areaInv d L * (∑' i, ‖c i‖) ≤ M ∧
        HasSum (fun i ↦ c i • rankOne ℂ (basis d (x i)) (basis d (y i)))
          (ColdSurface.sample b p bnd L θ - ColdRefine.refined b p bnd L N θ) := by
  obtain ⟨C, hC, hcover⟩ := ColdSurface.covers bnd smooth
  obtain ⟨w, hw, g, _⟩ := ColdDecay.uniform b p zero_lt_one
  refine ⟨2 * C * price w 1, by positivity [price_nn hw], ?_⟩
  intro L hL N hN θ hθ
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have harea : 0 < areaInv d L := by unfold areaInv; positivity
  obtain ⟨V, hV⟩ := hcover L hL
  have h0 := sample_refined_expansion b p bnd hV hN hθ
  refine ⟨(d → Fin N) × Index V, fun q ↦ xsite q.2, fun q ↦ ysite q.2,
    sampleCoeff b p bnd L V N θ, h0.1, ?_, h0.2.2⟩
  have hK : 0 < (Fintype.card (d → Fin N) : ℝ) := by exact_mod_cast residue_card_pos (d := d) hN
  have hs : (∑ v : d → Fin N, ∑' z, ‖diff b p bnd L V θ (ColdGrid.offset v θ) z‖) ≤
      ∑ _ : d → Fin N, 2 * ((C / areaInv d L) * price w 1) :=
    Finset.sum_le_sum fun v _ ↦ diff_norm_sum b p bnd hV hw g hθ (ColdGrid.offset_mem hN v hθ)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hh := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hK.le)
  rw [← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul] at hh
  rw [h0.2.1]
  refine (mul_le_mul_of_nonneg_left hh harea.le).trans_eq ?_
  field_simp

end Lattice.ColdGridRank
