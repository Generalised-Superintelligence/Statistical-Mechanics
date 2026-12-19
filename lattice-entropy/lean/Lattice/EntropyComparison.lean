module

public import Lattice.SamplingFloor
public import Lattice.PlaneCutPlanar
public import Lattice.WindowTests
public import Lattice.TangentSign

/-!
# Uniform two-sided comparison of the shift discrepancies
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
namespace Lattice.EntropyComparison

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}
  {S : Set (UnitAddTorus d)} {α : ℝ}

theorem geometry (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (region D)) : Geometry bnd := by
  intro B δ p
  filter_upwards [PlaneCut.eventually_planar_exact bnd smooth B p] with L h
  exact fun θ ht V v z => h z θ V ht (fun x => (v x).mpr)

theorem error_sub (op : IsOpen D) (bnd : Bornology.IsBounded D)
    {L : ℝ} (p : 0 < L) (θ : d → ℝ) (q r : Finset (d → ℤ) → ℝ) :
    error (fun A => q A - r A) bnd L θ = error q bnd L θ - error r bnd L θ := by
  unfold error
  rw [mean_sub q r _ (sites_integrable op bnd p q) (sites_integrable op bnd p r)]
  ring

theorem error_scale (bnd : Bornology.IsBounded D)
    (L : ℝ) (θ : d → ℝ) (M : ℝ) (q : Finset (d → ℤ) → ℝ) :
    error (fun A => M * q A) bnd L θ = M * error q bnd L θ := by
  unfold error mean
  rw [integral_const_mul]
  ring

/-- Order is used only to telescope a finite set of sites on a level. -/
theorem uniform (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (region D)) (m : MeasurableSet S)
    (p : 0 < α) {ε : ℝ} (e : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ L : ℝ in atTop, ∀ θ ∈ unitCell,
      let v := error (trace (sea m) variance) bnd L θ
      let s := error (trace (sea m) (entropy α)) bnd L θ
      (-ε) ≤ v ∧ v - ε ≤ s ∧ s ≤ M * v + ε := by
  let _ : LinearOrder d := LinearOrder.lift' (Fintype.equivFin d) (Fintype.equivFin d).injective
  obtain ⟨C,c,H⟩ := SamplingFloor.uniform op bnd smooth (geometry bnd smooth)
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
  rw [error_sub op bnd hL] at h₂
  rw [error_sub op bnd hL, error_scale] at h₃
  exact ⟨(neg_le_neg lo).trans (h₁ θ ht), by linarith only [h₂, lo],
    by linarith only [h₃, hi]⟩

#print axioms uniform

end Lattice.EntropyComparison
