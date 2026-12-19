module

public import Lattice.ResponseLimitMatrix

@[expose] public section

noncomputable section

open scoped InnerProductSpace Classical Topology
open Filter

namespace Lattice.ResponseLimit

open LayerFactor LayerSchur LayerResponse SectorInverse
open SiteMask (mask)

variable {G κ : Type*}

/-- The finite-layer trace response converges to that of the limiting
Schur complement and variation, whenever the limiting restriction is invertible. -/
theorem trace_response_limit [DecidableEq G] (E : Finset G) {S : κ → Set G} {T : Set G} {l : Filter κ}
    (hS : ∀ i, ∀ᶠ k in l, i ∈ S k ↔ i ∈ T)
    {A : Operator G} {w : ℂ} {c : ℝ} (hA : Sector A w c) (hc : c ≤ w.re) (D : Operator G)
    (hu : IsUnit (restrict E (Schur (mask T) A))) :
    Tendsto (fun k ↦ traceResponse E (mask (S k)) A D) l
      (𝓝 (traceResponse E (mask T) A D)) := by
  let Bk (k : κ) := restrict E (Schur (mask (S k)) A)
  let Dk (k : κ) := restrict E (tangent (mask (S k)) A D)
  let b := restrict E (Schur (mask T) A)
  let d := restrict E (tangent (mask T) A D)
  have hb : Tendsto Bk l (𝓝 b) := @restrict_schur_strong G κ E S T l hS A w c hA hc
  have hd : Tendsto Dk l (𝓝 d) := @restrict_tangent_strong G κ E S T l hS A w c hA hc D
  change Tendsto (fun k ↦ Matrix.trace ((Bk k)⁻¹ * Dk k)) l (𝓝 (Matrix.trace (b⁻¹ * d)))
  exact @trace_inverse_mul_strong κ E _ _ Bk Dk b d l hb hd hu

end Lattice.ResponseLimit
