module

public import Lattice.LayerResponse
public import Lattice.SiteMaskLimit
public import Lattice.SectorInverseProjection

@[expose] public section

noncomputable section

open scoped InnerProductSpace Classical Topology
open Filter ContinuousLinearMap

namespace Lattice.ResponseLimit

open LayerFactor LayerSchur LayerResponse SectorInverse
open SiteMask (mask selfAdjoint square norm_mask_le tendsto_mask)

variable {G κ : Type*}

theorem diagonal_sector (S : Set G) {A : Operator G} {w : ℂ} {c : ℝ}
    (hA : Sector A w c) (hc : c ≤ w.re) : Sector (diagonal (mask S) A) w c :=
  sector_padded hA (selfAdjoint S).adjoint_eq (square S) hc

theorem middle_norm (S : Set G) {A : Operator G} {w : ℂ} {c : ℝ}
    (hA : Sector A w c) (hc : c ≤ w.re) : ‖middle (mask S) A‖ ≤ c⁻¹ := by
  have hi := norm_inverse_le (diagonal_sector S hA hc)
  have hp := norm_mask_le S
  have hnn := norm_nonneg (Ring.inverse (diagonal (mask S) A))
  have h1 : ‖mask S * Ring.inverse (diagonal (mask S) A)‖ ≤ c⁻¹ := by
    calc
      _ ≤ ‖mask S‖ * ‖Ring.inverse (diagonal (mask S) A)‖ := norm_mul_le _ _
      _ ≤ ‖Ring.inverse (diagonal (mask S) A)‖ := mul_le_of_le_one_left hnn hp
      _ ≤ c⁻¹ := hi
  unfold middle
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hp).trans h1)

/-- Strong convergence of the inverse padded diagonal for varying sites. -/
theorem diagonal_inverse_strong {S : κ → Set G} {T : Set G} {l : Filter κ}
    (hS : ∀ i, ∀ᶠ k in l, i ∈ S k ↔ i ∈ T)
    {A : Operator G} {w : ℂ} {c : ℝ} (hA : Sector A w c) (hc : c ≤ w.re) (x : Space G) :
    Tendsto (fun k ↦ Ring.inverse (diagonal (mask (S k)) A) x) l
      (𝓝 (Ring.inverse (diagonal (mask T) A) x)) := by
  exact tendsto_padded_inverse (tendsto_mask S T l hS)
    (fun y ↦ tendsto_const_nhds (x := A y)) (fun k ↦ (selfAdjoint (S k)).adjoint_eq)
    (fun k ↦ square (S k)) (selfAdjoint T).adjoint_eq (square T)
    (C := ‖A‖ + 1) (by positivity) (fun _ ↦ by linarith)
    (fun _ ↦ hA) hA hc x

/-- Strong convergence of the response resolvent restricted to the
eliminated sites, even while the site set varies. -/
theorem middle_strong {S : κ → Set G} {T : Set G} {l : Filter κ}
    (hS : ∀ i, ∀ᶠ k in l, i ∈ S k ↔ i ∈ T)
    {A : Operator G} {w : ℂ} {c : ℝ} (hA : Sector A w c) (hc : c ≤ w.re) (x : Space G) :
    Tendsto (fun k ↦ middle (mask (S k)) A x) l (𝓝 (middle (mask T) A x)) := by
  have h1 := tendsto_apply_bounded (diagonal_inverse_strong hS hA hc) (tendsto_mask S T l hS x)
    (inv_pos.mpr hA.positive) (fun k ↦ norm_inverse_le (diagonal_sector (S k) hA hc))
  exact tendsto_apply_bounded (T := fun k ↦ mask (S k)) (U := mask T)
    (tendsto_mask S T l hS) h1 zero_lt_one (fun k ↦ norm_mask_le (S k))

/-- The Schur complement depends strongly continuously on the eliminated
site set. -/
theorem schur_strong {S : κ → Set G} {T : Set G} {l : Filter κ}
    (hS : ∀ i, ∀ᶠ k in l, i ∈ S k ↔ i ∈ T)
    {A : Operator G} {w : ℂ} {c : ℝ} (hA : Sector A w c) (hc : c ≤ w.re) (x : Space G) :
    Tendsto (fun k ↦ Schur (mask (S k)) A x) l (𝓝 (Schur (mask T) A x)) := by
  simp only [formula, sub_apply, mul_apply_eq_comp]
  exact tendsto_const_nhds.sub ((A.continuous.tendsto _).comp (middle_strong hS hA hc (A x)))

/-- Strong convergence of the first Schur variation in a fixed bounded
operator direction. -/
theorem tangent_strong {S : κ → Set G} {T : Set G} {l : Filter κ}
    (hS : ∀ i, ∀ᶠ k in l, i ∈ S k ↔ i ∈ T)
    {A : Operator G} {w : ℂ} {c : ℝ} (hA : Sector A w c) (hc : c ≤ w.re)
    (D : Operator G) (x : Space G) :
    Tendsto (fun k ↦ tangent (mask (S k)) A D x) l (𝓝 (tangent (mask T) A D x)) := by
  let R (k : κ) := middle (mask (S k)) A
  let U := middle (mask T) A
  have hr : ∀ v, Tendsto (fun k ↦ R k v) l (𝓝 (U v)) := middle_strong hS hA hc
  have hb (k : κ) : ‖R k‖ ≤ c⁻¹ := middle_norm (S k) hA hc
  have h1 : Tendsto (fun k ↦ D (R k (A x))) l (𝓝 (D (U (A x)))) :=
    (D.continuous.tendsto _).comp (hr (A x))
  have h2 : Tendsto (fun k ↦ R k (D (R k (A x)))) l (𝓝 (U (D (U (A x))))) :=
    tendsto_apply_bounded hr h1 (inv_pos.mpr hA.positive) hb
  have h3 : Tendsto (fun k ↦ A (R k (D (R k (A x))))) l (𝓝 (A (U (D (U (A x)))))) :=
    (A.continuous.tendsto _).comp h2
  have h4 : Tendsto (fun k ↦ A (R k (D x))) l (𝓝 (A (U (D x)))) :=
    (A.continuous.tendsto _).comp (hr (D x))
  exact ((tendsto_const_nhds.sub h1).add h3).sub h4

end Lattice.ResponseLimit
