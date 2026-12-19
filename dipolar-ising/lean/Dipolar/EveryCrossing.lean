module

public import Dipolar.SmallBlock
public import Dipolar.SmallPair
public import Dipolar.BroadCrossing
public import Dipolar.SecondSelection

/-!
# All ordinary crossings, including every stripe width
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.OrdinaryTie (phase)
open Dipolar.FirstBand (s)
open Dipolar.RunLength (E)
open scoped Classical
namespace Dipolar.EveryCrossing

variable {h w : ℕ}

theorem narrow (p : 3 ≤ h) (q : h ≤ 5) (k : w = h ∨ w = h+1) :
    RunCatalog.Cut w (s h) (ColumnCriterion.Cutoff h w) := by
  rw [ColumnCriterion.Cutoff,ite_eq_right (by omega : h ≠ 2)]
  intro A d t
  by_contra v
  have c : SmallMarks.Candidate h w A := ⟨p,q,k,v,t⟩
  rcases SmallShapes.classify d c with r|r
  · exact SmallPair.exclude c r
  exact SmallBlock.exclude c r

theorem test (p : 2 ≤ h) : ColumnCriterion.Test h := by
  by_cases b : h = 2
  · subst h;exact SecondSelection.test
  rcases le_or_gt h 5 with q|q
  · exact ⟨narrow (by omega) q (.inl rfl),narrow (by omega) q (.inr rfl)⟩
  exact BroadCrossing.test (by omega)

/-- Both excitation spectra through the common cutoff, the gap comparison, the leading
    shift of the transition and the selection of the wider phase at fixed exchange. -/
theorem theorem_six (a : 3 ≤ h) : HeatRange.Classification h :=
  HeatRange.classify a (test (by omega))

theorem shift_and_selection (a : 2 ≤ h) :
    (∃ u b J f, Coexistence.Curve h false u b J f ∧ RunTransfer.location h J) ∧
      FixedExchange.selected h false (h+1) :=
  ColumnCriterion.thermal a (test a)

theorem ordinary (a : 2 ≤ w) {J : ℝ} (u : LinePhase.band false J w) {D : Finset Site}
    {y : Config} (g : Agrees D (phase w) y) (z : y ≠ phase w) :
    E w J ≤ difference J D (phase w) y ∧
      (difference J D (phase w) y = E w J ↔ RunBands.best w y) :=
  ColumnCriterion.ordinary a u (fun _ => test (by omega)) (test a) g z

end Dipolar.EveryCrossing
