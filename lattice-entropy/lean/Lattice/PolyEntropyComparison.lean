module

public import Lattice.PolyEntropyCost

@[expose] public section

noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Classical Pointwise
open Lattice.Crystal Lattice.Atoms Lattice.Rescale Lattice.ConvexSample Lattice.Symbol
open Lattice.SamplingFloor Lattice.SiteTrace
open Continuum.Renyi (entropy)
open Lattice.LayerTransfer (variance)
open Lattice.SamplingPoly (FlatBoundary)

namespace Lattice.PolyEntropy

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}
    {S : Set (UnitAddTorus d)} {α : ℝ}

/-- The same two-sided entropy-versus-variance comparison holds
uniformly over translations of a polyhedral sample. -/
theorem entropy_comparison (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (flat : FlatBoundary (region D)) (regular : interior (closure (region D)) = region D)
    (m : MeasurableSet S) (p : 0 < α) {ε : ℝ} (e : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ L : ℝ in atTop, ∀ θ ∈ unitCell,
      let v := error (trace (sea m) variance) bnd L θ
      let s := error (trace (sea m) (entropy α)) bnd L θ
      (-ε) ≤ v ∧ v - ε ≤ s ∧ s ≤ M * v + ε := by
  let _ : LinearOrder d := LinearOrder.lift' (Fintype.equivFin d) (Fintype.equivFin d).injective
  obtain ⟨C,c,H⟩ := floor_uniform op bnd flat regular
  let δ := ε / (2*C+1)
  have pos : 0 < δ := by unfold δ; positivity
  have eq : δ * (2*C+1) = ε := div_mul_cancel₀ _ (by positivity)
  have lo : C * (0+δ) ≤ ε := by nlinarith [mul_nonneg c pos.le]
  have hi : C * (δ+δ) ≤ ε := by nlinarith
  have tests := TangentSign.tested m
  obtain ⟨M,b,upper⟩ := WindowTests.scaled_variance_minus_entropy tests p pos
  refine ⟨M,b,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),
    H _ 0 le_rfl (WindowTests.variance_rule tests) δ pos,
    H _ 0 le_rfl (WindowTests.entropy_minus_variance tests p) δ pos,
    H _ δ pos.le upper δ pos] with L hL h₁ h₂ h₃
  intro θ ht
  specialize h₂ θ ht
  specialize h₃ θ ht
  rw [EntropyComparison.error_sub op bnd hL] at h₂
  rw [EntropyComparison.error_sub op bnd hL, EntropyComparison.error_scale] at h₃
  exact ⟨(neg_le_neg lo).trans (h₁ θ ht), by linarith only [h₂, lo],
    by linarith only [h₃, hi]⟩

theorem filled_bounds (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (flat : FlatBoundary (region D)) (regular : interior (closure (region D)) = region D)
    (m : MeasurableSet S) (p : 0 < α) {L : ℕ → ℝ} (large : Tendsto L atTop atTop)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell) :
    DiscrepancyBounds.Bounds (fun n => error (trace (sea m) (entropy α)) bnd (L n) (θ n))
      (fun n => error (trace (sea m) variance) bnd (L n) (θ n)) := by
  intro ε e
  obtain ⟨M,b,h⟩ := entropy_comparison op bnd flat regular m p e
  exact ⟨M,b,(large.eventually h).mono fun n u => u (θ n) (ht n)⟩

#print axioms filled_bounds

end Lattice.PolyEntropy
