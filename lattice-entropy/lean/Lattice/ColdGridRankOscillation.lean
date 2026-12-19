module

public import Lattice.ColdGridRank
public import Lattice.ColdOscillation

@[expose] public section

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate BigOperators
open InnerProductSpace
open Lattice.ColdRank Lattice.Crystal Lattice.Rescale
open Lattice.LatticeFourier (basis)
open Lattice.Atoms (region)

namespace Lattice.ColdGridRank

universe u
variable {d : Type u} [Fintype d] {r : ℝ} {D : Set (d → ℝ)}
variable (b : d → ℝ) (p : 0 < r) (bnd : Bornology.IsBounded D)

/-- The oscillation of the refined operator between arbitrary shifts has
an absolutely summable rank-one expansion of surface-order cost O(1/N). -/
theorem refined_refined_rank (smooth : Continuum.GraphWindow.Smooth (region D)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ L : ℝ, 1 ≤ L → ∀ N : ℕ, 0 < N → ∀ θ ∈ unitCell, ∀ φ ∈ unitCell,
      ∃ (ι : Type u) (x y : ι → (d → ℤ)) (c : ι → ℂ),
        Summable (fun i ↦ ‖c i‖) ∧ areaInv d L * (∑' i, ‖c i‖) ≤ M / (N : ℝ) ∧
        HasSum (fun i ↦ c i • rankOne ℂ (basis d (x i)) (basis d (y i)))
          (ColdRefine.refined b p bnd L N θ - ColdRefine.refined b p bnd L N φ) := by
  obtain ⟨C, hC, hcover⟩ := ColdSurface.covers bnd smooth
  obtain ⟨M, hM, hosc⟩ := ColdOscillation.uniform_cover b p bnd smooth C hC
  refine ⟨M, hM, ?_⟩
  intro L hL N hN θ hθ φ hφ
  obtain ⟨V, hV⟩ := hcover L hL
  have h0 := refined_refined_expansion b p bnd hV hN hθ hφ
  refine ⟨(d → Fin N) × Index V, fun q ↦ xsite q.2, fun q ↦ ysite q.2,
    refinedCoeff b p bnd L V N θ φ, h0.1, ?_, h0.2.2⟩
  rw [h0.2.1, ColdGrid.cardinal]
  push_cast
  rw [← mul_assoc]
  exact hosc L hL V hV N hN θ hθ φ hφ

end Lattice.ColdGridRank
