module

public import Lattice.OuterPuritySeaAtom

/-! The exterior entropy equals the finite interior entropy for a pure sea. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
open Lattice.Symbol
open Continuum.Renyi (entropy)
namespace Lattice.OuterPurity

variable {d : Type*} [Fintype d] {Γ : Set (UnitAddTorus d)}

theorem exterior_change_sea (m : MeasurableSet Γ) {U : ℕ → Finset (d → ℤ)}
    (hU : OuterTrace.Exhausts U) (E : Finset (d → ℤ)) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n => SiteTrace.trace (sea m) (entropy α) (U n ∪ E) -
      SiteTrace.trace (sea m) (entropy α) (U n \ E)) atTop
      (𝓝 (-SiteTrace.trace (sea m) (entropy α) E)) :=
  exterior_change m U E (fun _ u hy => atom_zero m hU E hy u) hα

/-- The exterior trace change for a sea is its finite interior entropy. -/
theorem entropyOuter_eq (m : MeasurableSet Γ) {α : ℝ} (hα : 0 < α) :
    OuterTrace.entropyOuter (sea m) hα = SiteTrace.trace (sea m) (entropy α) := by
  funext E
  let U := InsertionLimit.exhaust (d → ℤ)
  have hU : OuterTrace.Exhausts U := fun i => InsertionLimit.exhaust_eventually i
  have hU' : OuterTrace.Exhausts (fun n => U n ∪ E) := by
    intro i
    filter_upwards [hU i] with n hn
    exact Finset.mem_union_left _ hn
  have eq (n : ℕ) : (U n ∪ E) \ E = U n \ E := by
    ext x
    simp
  have target := (exterior_change_sea m hU E hα).neg
  simp only [neg_neg,neg_sub] at target
  have outer := OuterTrace.outer_tendsto (TraceLimit.entropy_trace_rule (sea m) hα) hU' E
  simp only [eq] at outer
  exact tendsto_nhds_unique outer target

/-- Half the mutual-information trace of a filled sea is exactly the
finite Rényi entropy trace, including the von Neumann case. -/
theorem entropyM_eq (m : MeasurableSet Γ) {α : ℝ} (hα : 0 < α) :
    OuterTrace.entropyM (sea m) hα = SiteTrace.trace (sea m) (entropy α) := by
  funext E
  change (SiteTrace.trace (sea m) (entropy α) E + OuterTrace.entropyOuter (sea m) hα E)/2 = _
  rw [entropyOuter_eq m hα]
  ring

#print axioms entropyOuter_eq
#print axioms entropyM_eq

end Lattice.OuterPurity
