module

public import Lattice.ColdSurface
public import Lattice.ColdRefineGrid

@[expose] public section

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate BigOperators
open ContinuousLinearMap InnerProductSpace
open Lattice.ColdRank
open Lattice.LatticeFourier (Torus basis)

namespace Lattice.ColdGridRank

universe u v
variable {d : Type u} [Fintype d] {ρ : Type v} [Fintype ρ]

def xsite {V : (d → ℤ) → Finset (d → ℤ)} (z : ColdRank.Index V) : d → ℤ := z.2.val + z.1.1

def ysite {V : (d → ℤ) → Finset (d → ℤ)} (z : ColdRank.Index V) : d → ℤ := z.2.val + z.1.2

def averageCoeff {V : (d → ℤ) → Finset (d → ℤ)} (a : ρ → ColdRank.Index V → ℂ)
    (p : ρ × ColdRank.Index V) : ℂ := (Fintype.card ρ : ℂ)⁻¹ * a p.1 p.2

omit [Fintype d] in
theorem norm_averageCoeff {V : (d → ℤ) → Finset (d → ℤ)} (a : ρ → ColdRank.Index V → ℂ)
    (p : ρ × ColdRank.Index V) : ‖averageCoeff a p‖ = (Fintype.card ρ : ℝ)⁻¹ * ‖a p.1 p.2‖ := by
  rw [averageCoeff, norm_mul, norm_inv, Complex.norm_natCast]

/-- An average of absolutely summable rank-one expansions, with the exact
total absolute coefficient mass of the combined expansion. -/
theorem average_rank {V : (d → ℤ) → Finset (d → ℤ)} (a : ρ → ColdRank.Index V → ℂ)
    (F : ρ → Torus d →L[ℂ] Torus d)
    (ha : ∀ r, Summable fun z ↦ ‖a r z‖)
    (hF : ∀ r, HasSum (fun z ↦ a r z • rankOne ℂ (basis d (xsite z)) (basis d (ysite z))) (F r)) :
    Summable (fun p ↦ ‖averageCoeff a p‖) ∧
    (∑' p, ‖averageCoeff a p‖) = (Fintype.card ρ : ℝ)⁻¹ * ∑ r, ∑' z, ‖a r z‖ ∧
    HasSum (fun p : ρ × ColdRank.Index V ↦ averageCoeff a p •
      rankOne ℂ (basis d (xsite p.2)) (basis d (ysite p.2)))
      ((Fintype.card ρ : ℂ)⁻¹ • ∑ r, F r) := by
  have hs : Summable (fun p : ρ × ColdRank.Index V ↦ ‖a p.1 p.2‖) :=
    (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨ha, Summable.of_finite⟩
  have hs' : Summable (fun p ↦ ‖averageCoeff a p‖) := by
    simp_rw [norm_averageCoeff]
    exact hs.mul_left _
  refine ⟨hs', ?_, ?_⟩
  · simp_rw [norm_averageCoeff]
    rw [tsum_mul_left, hs.tsum_prod, tsum_fintype]
  · let g (p : ρ × ColdRank.Index V) := averageCoeff a p •
        rankOne ℂ (basis d (xsite p.2)) (basis d (ysite p.2))
    have hg : Summable g := hs'.of_norm_bounded (fun p ↦ rank_norm _
      ((basis d).orthonormal.norm_eq_one _).le ((basis d).orthonormal.norm_eq_one _).le)
    have hg' (r : ρ) : HasSum (fun z ↦ g (r,z)) ((Fintype.card ρ : ℂ)⁻¹ • F r) := by
      refine ((hF r).const_smul ((Fintype.card ρ : ℂ)⁻¹)).congr_fun fun z ↦ ?_
      simp [g, averageCoeff, smul_smul]
    have eq : (∑' p, g p) = (Fintype.card ρ : ℂ)⁻¹ • ∑ r, F r := by
      rw [hg.tsum_prod, tsum_fintype]
      simp only [fun r ↦ (hg' r).tsum_eq]
      rw [Finset.smul_sum]
    exact eq ▸ hg.hasSum

end Lattice.ColdGridRank
