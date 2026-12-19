module

public import Lattice.ColdGridRankAverage

@[expose] public section

noncomputable section
open scoped Classical Pointwise InnerProductSpace ComplexConjugate BigOperators
open ContinuousLinearMap InnerProductSpace
open Lattice.ColdRank Lattice.Crystal Lattice.Rescale
open Lattice.LatticeFourier (Torus basis)

namespace Lattice.ColdGridRank

universe u v
variable {d : Type u} [Fintype d] {ρ : Type v} [Fintype ρ] {r : ℝ} {D : Set (d → ℝ)}
variable (b : d → ℝ) (p : 0 < r) (bnd : Bornology.IsBounded D)
variable {L C : ℝ} {V : (d → ℤ) → Finset (d → ℤ)}

def diff (L : ℝ) (V : (d → ℤ) → Finset (d → ℤ)) (t u : d → ℝ) (z : Index V) : ℂ :=
  ColdSurface.entry b p bnd L V t z - ColdSurface.entry b p bnd L V u z

theorem diff_summable (h : ColdSurface.Cover bnd L V C) {t u : d → ℝ}
    (ht : t ∈ unitCell) (hu : u ∈ unitCell) : Summable (fun z ↦ ‖diff b p bnd L V t u z‖) := by
  apply ((ColdSurface.absolute b p bnd h ht).add (ColdSurface.absolute b p bnd h hu)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _)
  intro z
  exact norm_sub_le _ _

theorem diff_rank (h : ColdSurface.Cover bnd L V C) {t u : d → ℝ} (ht : t ∈ unitCell) (hu : u ∈ unitCell) :
    HasSum (fun z : Index V ↦ diff b p bnd L V t u z • rankOne ℂ (basis d (xsite z)) (basis d (ysite z)))
      (ColdSurface.sample b p bnd L t - ColdSurface.sample b p bnd L u) := by
  have h1 := ColdSurface.rank_sum b p bnd h ht
  have h2 := ColdSurface.rank_sum b p bnd h hu
  have hs := h1.sub h2
  rw [sub_sub_sub_cancel_right] at hs
  exact hs.congr_fun fun z ↦ by simp only [diff, xsite, ysite, sub_smul]

theorem diff_norm_sum (h : ColdSurface.Cover bnd L V C) {w : (d → ℤ) → ℝ}
    (hw : Envelope w 1) (g : ∀ t ∈ unitCell, ∀ i, ‖ColdDecay.c b p t i‖ ≤ w i)
    {t u : d → ℝ} (ht : t ∈ unitCell) (hu : u ∈ unitCell) :
    (∑' z, ‖diff b p bnd L V t u z‖) ≤ 2 * ((C / areaInv d L) * price w 1) := by
  have hmajor := ColdSurface.majorant bnd h hw
  have hb (z : Index V) : ‖diff b p bnd L V t u z‖ ≤ 2 * (w z.1.1 * w z.1.2) := by
    exact (norm_sub_le _ _).trans ((add_le_add (ColdSurface.entry_bound b p bnd L V (g t ht) z)
      (ColdSurface.entry_bound b p bnd L V (g u hu) z)).trans_eq (by ring))
  have hs := (diff_summable b p bnd h ht hu).tsum_le_tsum hb (hmajor.1.mul_left 2)
  rw [tsum_mul_left] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left hmajor.2 (by norm_num))

theorem averaged_difference (h : ColdSurface.Cover bnd L V C) (t u : ρ → d → ℝ)
    (ht : ∀ v, t v ∈ unitCell) (hu : ∀ v, u v ∈ unitCell) :
    let a := fun v ↦ diff b p bnd L V (t v) (u v)
    Summable (fun q ↦ ‖averageCoeff a q‖) ∧
    (∑' q, ‖averageCoeff a q‖) = (Fintype.card ρ : ℝ)⁻¹ * ∑ v, ∑' z, ‖a v z‖ ∧
    HasSum (fun q : ρ × Index V ↦ averageCoeff a q •
      rankOne ℂ (basis d (xsite q.2)) (basis d (ysite q.2)))
      ((Fintype.card ρ : ℂ)⁻¹ • ∑ v,
        (ColdSurface.sample b p bnd L (t v) - ColdSurface.sample b p bnd L (u v))) :=
  average_rank _ _ (fun v ↦ diff_summable b p bnd h (ht v) (hu v))
    (fun v ↦ diff_rank b p bnd h (ht v) (hu v))

theorem refined_norm (L : ℝ) (N : ℕ) (θ : d → ℝ) : ‖ColdRefine.refined b p bnd L N θ‖ ≤ 1 := by
  rw [ColdRefine.refined, norm_smul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))).trans ?_
  have h : (∑ v : d → Fin N, ‖ColdPad.frame b p (ConvexSample.sites bnd L (ColdGrid.offset v θ)) (ColdGrid.offset v θ)‖)
      ≤ ∑ _ : d → Fin N, (1 : ℝ) :=
    Finset.sum_le_sum fun _ _ ↦ ColdProjection.frame_bound _ _ _ _
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Nat.cast_nonneg _))).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_le_one

end Lattice.ColdGridRank
