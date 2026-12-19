module

public import Lattice.ResponseLimit
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

noncomputable section

open scoped InnerProductSpace Classical Topology
open Filter

namespace Lattice.ResponseLimit

open LayerFactor LayerSchur LayerResponse SectorInverse
open SiteMask (mask)

variable {G κ : Type*}

/-- Restriction to a fixed finite site set turns strong operator convergence
into ordinary matrix convergence. -/
theorem restrict_strong (E : Finset G) {A : κ → Operator G} {B : Operator G} {l : Filter κ}
    (h : ∀ x, Tendsto (fun k ↦ A k x) l (𝓝 (B x))) :
    Tendsto (fun k ↦ restrict E (A k)) l (𝓝 (restrict E B)) := by
  change Tendsto (fun k ↦ fun i j : E ↦ entry (A k) i.1 j.1) l
    (@nhds (E → E → ℂ) (inferInstance : TopologicalSpace (E → E → ℂ))
      (fun i j : E ↦ entry B i.1 j.1))
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro j
  exact Filter.Tendsto.inner (𝕜 := ℂ) tendsto_const_nhds (h (point j.1))

theorem restrict_schur_strong (E : Finset G) {S : κ → Set G} {T : Set G} {l : Filter κ}
    (hS : ∀ i, ∀ᶠ k in l, i ∈ S k ↔ i ∈ T)
    {A : Operator G} {w : ℂ} {c : ℝ} (hA : Sector A w c) (hc : c ≤ w.re) :
    Tendsto (fun k ↦ restrict E (Schur (mask (S k)) A)) l (𝓝 (restrict E (Schur (mask T) A))) :=
  restrict_strong E (schur_strong hS hA hc)

theorem restrict_tangent_strong (E : Finset G) {S : κ → Set G} {T : Set G} {l : Filter κ}
    (hS : ∀ i, ∀ᶠ k in l, i ∈ S k ↔ i ∈ T)
    {A : Operator G} {w : ℂ} {c : ℝ} (hA : Sector A w c) (hc : c ≤ w.re) (D : Operator G) :
    Tendsto (fun k ↦ restrict E (tangent (mask (S k)) A D)) l
      (𝓝 (restrict E (tangent (mask T) A D))) :=
  restrict_strong E (tangent_strong hS hA hc D)

/-- Matrix inverse and trace-product are continuous at an invertible
limiting matrix, allowing singular matrices away from the limit. -/
theorem trace_inverse_mul_strong {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B D : κ → Matrix ι ι ℂ} {b d : Matrix ι ι ℂ} {l : Filter κ}
    (hb : Tendsto B l (𝓝 b)) (hd : Tendsto D l (𝓝 d)) (hu : IsUnit b) :
    Tendsto (fun k ↦ Matrix.trace ((B k)⁻¹ * D k)) l (𝓝 (Matrix.trace (b⁻¹ * d))) := by
  have hdet : b.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det b).mp hu).ne_zero
  have hinv : ContinuousAt Ring.inverse b.det := by
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hdet
  have h1 : Tendsto (fun k ↦ (B k)⁻¹) l (𝓝 b⁻¹) :=
    (continuousAt_matrix_inv b hinv).tendsto.comp hb
  have htrace : Continuous (Matrix.trace : Matrix ι ι ℂ → ℂ) := by
    change Continuous (fun C : Matrix ι ι ℂ ↦ ∑ i, C i i)
    exact continuous_finsetSum _ (fun i _ ↦ continuous_apply_apply i i)
  exact (htrace.tendsto _).comp (h1.mul hd)

/-- Trace of the inverse finite Schur restriction times the restricted variation. -/
def traceResponse [DecidableEq G] (E : Finset G) (P A D : Operator G) : ℂ :=
  Matrix.trace ((restrict E (Schur P A))⁻¹ * restrict E (tangent P A D))

end Lattice.ResponseLimit
