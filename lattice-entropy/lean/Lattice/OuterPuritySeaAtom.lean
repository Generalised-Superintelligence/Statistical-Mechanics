module

public import Lattice.OuterPurity
public import Lattice.AtomLimit
public import Lattice.OuterSchurProjection
public import Lattice.SiteTiltReflect
public import Lattice.OuterTrace

/-! Complementary entropy of a projection occupation. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
open Lattice.Symbol
open Lattice.SiteChange
namespace Lattice.OuterPurity

variable {d : Type*} [Fintype d] {Γ : Set (UnitAddTorus d)}

theorem exterior_matches {U : ℕ → Finset (d → ℤ)} (hU : OuterTrace.Exhausts U)
    (E : Finset (d → ℤ)) :
    InsertionLimit.Matches (fun n => U n \ E) ((E : Set (d → ℤ))ᶜ) := by
  intro i
  filter_upwards [hU i] with n hn
  simp [hn]

theorem outer_value (m : MeasurableSet Γ) (E : Finset (d → ℤ))
    {y : ℝ} (p : 0 < y) (u : ℝ) :
    AtomLimit.value (sea m) E ((E : Set (d → ℤ))ᶜ) (SiteTilt.field y u) =
      -SiteTrace.trace (sea m) (fun x => PoissonTest.atom y u (1-x)) E := by
  have hp := SiteTilt.angle p u
  have hz : |(SiteTilt.field y u).im| < Real.pi := by
    rw [abs_of_pos hp.1]
    exact hp.2
  unfold AtomLimit.value ResponseLimit.traceResponse
  rw [OuterSchur.filled_outer_trace E m hz]
  simpa only [SiteTilt.M,SiteTilt.D] using SiteTilt.reflected (sea m) E p u

/-- For a sea projection the two atom responses cancel on the entire
exterior of a finite set, for any exhausting sequence of ambient samples. -/
theorem atom_zero (m : MeasurableSet Γ) {U : ℕ → Finset (d → ℤ)}
    (hU : OuterTrace.Exhausts U) (E : Finset (d → ℤ)) {y : ℝ} (p : 0 < y) (u : ℝ) :
    Tendsto (fun n => functional (sea m) (U n) E (PoissonTest.atom y u)) atTop (𝓝 0) := by
  have hp := SiteTilt.angle p u
  have hz : |(SiteTilt.field y u).im| < Real.pi := by
    rw [abs_of_pos hp.1]
    exact hp.2
  have h := AtomLimit.limit (sea m) E (exterior_matches hU E)
    (fun n => Finset.sdiff_disjoint) p u (OuterSchur.filled_outer_unit E m hz)
  rw [outer_value m E p u] at h
  have hh := h.add (tendsto_const_nhds (x := SiteTrace.trace (sea m)
    (fun t => PoissonTest.atom y u (1-t)) E))
  change Tendsto (fun n => ChargeLimit.functional (sea m) (U n \ E) E (PoissonTest.atom y u) +
    SiteTrace.trace (sea m) (fun t => PoissonTest.atom y u (1-t)) E) atTop (𝓝 0)
  simpa only [neg_add_cancel] using hh

#print axioms atom_zero

end Lattice.OuterPurity
