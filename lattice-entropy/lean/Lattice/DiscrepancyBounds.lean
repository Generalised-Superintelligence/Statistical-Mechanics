module

public import Lattice.EntropyComparison

/-!
# Stability of discrepancy comparisons under a vanishing perturbation
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped Classical
open Lattice.SiteChange Lattice.LocalRule Lattice.EditWindows Lattice.OrderCost
open Lattice.FejerSymbol (box)
open Lattice.OrderBulk
open Lattice.TiedLayer
open MeasureTheory Lattice.Crystal Lattice.ShiftTrace
open Lattice.WindowMean Lattice.ConvexSample Lattice.Rescale Lattice.Atoms
open scoped Pointwise
open Lattice.SamplingFloor Lattice.Symbol Lattice.SiteTrace
open Continuum.Renyi (entropy)
open Lattice.LayerTransfer (variance)
namespace Lattice.DiscrepancyBounds

/-- An arbitrarily small additive tolerance is permitted. The upper
multiplier may depend on that tolerance but is uniform in the sample. -/
def Bounds (s v : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop,
    -ε ≤ v n ∧ v n - ε ≤ s n ∧ s n ≤ M * v n + ε

variable {s v s₀ v₀ : ℕ → ℝ}

theorem vanishing (h : Bounds s v) :
    Tendsto s atTop (𝓝 0) ↔ Tendsto v atTop (𝓝 0) := by
  constructor
  · intro a
    rw [Metric.tendsto_nhds]
    intro ε e
    obtain ⟨_,_,g⟩ := h (ε/3) (by positivity)
    filter_upwards [g, a.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))] with n u w
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [u.1], by linarith [u.2.1]⟩
  · intro a
    rw [Metric.tendsto_nhds]
    intro ε e
    obtain ⟨M,_,g⟩ := h (ε/3) (by positivity)
    have j : Tendsto (fun n => M * v n) atTop (𝓝 0) := by
      simpa only [mul_zero] using a.const_mul M
    filter_upwards [g, j.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))] with n u w
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [u.1,u.2.1], by linarith [u.2.2]⟩

theorem limits (h : Bounds s v) {x y : ℝ}
    (hs : Tendsto s atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) :
    0 ≤ y ∧ y ≤ x := by
  constructor
  · apply le_of_forall_pos_le_add
    intro ε e
    obtain ⟨_,_,g⟩ := h ε e
    have a : -ε ≤ y := ge_of_tendsto hv (g.mono fun _ u => u.1)
    linarith
  · apply le_of_forall_pos_le_add
    intro ε e
    obtain ⟨_,_,g⟩ := h ε e
    exact le_of_tendsto_of_tendsto hv (hs.add_const ε)
      (g.mono fun _ u => sub_le_iff_le_add.mp u.2.1)

theorem transfer (h : Bounds s₀ v₀)
    (hs : Tendsto (fun n => s n - s₀ n) atTop (𝓝 0))
    (hv : Tendsto (fun n => v n - v₀ n) atTop (𝓝 0)) : Bounds s v := by
  intro ε e
  have p : 0 < ε/4 := by positivity
  obtain ⟨M,b,g⟩ := h _ p
  have j : Tendsto (fun n => M * (v n - v₀ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hv.const_mul M
  refine ⟨M,b,?_⟩
  filter_upwards [g, Metric.tendsto_nhds.mp hs _ p, Metric.tendsto_nhds.mp hv _ p,
    Metric.tendsto_nhds.mp j _ p] with n u a c d
  simp only [Real.dist_eq,sub_zero,abs_lt] at a c d
  exact ⟨by linarith [u.1], by linarith [u.2.1], by linarith [u.2.2]⟩

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}
  {S : Set (UnitAddTorus d)} {α : ℝ}

theorem filled (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (region D)) (m : MeasurableSet S)
    (p : 0 < α) {L : ℕ → ℝ} (large : Tendsto L atTop atTop)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell) :
    Bounds (fun n => error (trace (sea m) (entropy α)) bnd (L n) (θ n))
      (fun n => error (trace (sea m) variance) bnd (L n) (θ n)) := by
  intro ε e
  obtain ⟨M,b,h⟩ := EntropyComparison.uniform op bnd smooth m p e
  exact ⟨M,b,(large.eventually h).mono fun n u => u (θ n) (ht n)⟩

#print axioms vanishing
#print axioms limits
#print axioms transfer
#print axioms filled

end Lattice.DiscrepancyBounds
