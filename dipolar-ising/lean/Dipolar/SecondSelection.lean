module

public import Dipolar.SecondSquares
public import Dipolar.RunFrame

/-!
# The second ordinary crossing and the full width-two band
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.OrdinaryTie (phase)
open Dipolar.FirstBand (s)
open Dipolar.RunEnergy (expense U)
open Dipolar.StripeFrame (chart pull)
open Dipolar.RunAnchors (allowed change)
open Dipolar.RunLength (E lengths)
open Dipolar.RunCatalog (Cut)
open Dipolar.RunSeparation (Safe)
open Dipolar.ColumnCriterion (Cutoff Test)
open scoped Classical
namespace Dipolar.SecondSelection

theorem first : Cut 2 (s 2) (555/100) := by
  intro A d c
  have t : SecondBudget.cheap 2 A := by
    norm_num [SecondBudget.cheap,SecondWitness.budget]
    linarith
  rcases SecondShapes.classify (.inl rfl) d t with b|⟨_,h⟩|⟨e,_⟩
  · exact b
  · exact ((SecondSquares.narrow_cost h).not_ge c).elim
  · contradiction

theorem second : Cut 3 (s 2) (455/100) := by
  intro A d c
  have t : SecondBudget.cheap 3 A := by
    norm_num [SecondBudget.cheap,SecondWitness.budget]
    linarith
  rcases SecondShapes.classify (.inr rfl) d t with b|⟨e,_⟩|⟨_,h⟩
  · exact b
  · contradiction
  · exact ((SecondOrdered.wide_cost h).not_ge c).elim

theorem test : Test 2 := ⟨first,second⟩

theorem theorem_five :
    RunFrame.spectrum 2 (s 2) (555/100) (fun n => n = 1) ∧
    RunFrame.spectrum 3 (s 2) (455/100) (fun n => n = 2) ∧
    E 2 (s 2) = U 2 (s 2) 1 ∧ E 3 (s 2) = U 3 (s 2) 2 ∧
    (∃ u b J f, Coexistence.Curve 2 false u b J f ∧
      ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ β : ℝ in Filter.atTop,
        |Real.exp (β*E 3 (s 2)) * (β*(J β⁻¹ - s 2)) + 2| ≤ C * Real.exp (-(β*r))) ∧
    FixedExchange.selected 2 false 3 := by
  refine ⟨RunFrame.realize RunSeparation.two first ?_,RunFrame.realize RunSeparation.three second ?_,
    by rw [E,EdgeTwo.lengths_two.1],by rw [E,EdgeTwo.lengths_three.1],
    ColumnCriterion.displacement test⟩
  · intro n
    by_cases p : 0 < n
    · rw [and_iff_right p,EdgeTwo.narrow p]
    simp only [p,false_and,show n ≠ 1 by omega]
  intro n
  by_cases p : 0 < n
  · rw [and_iff_right p,EdgeTwo.wide p]
  simp only [p,false_and,show n ≠ 2 by omega]

theorem band {J : ℝ} (h : LinePhase.band false J 2) {D : Finset Site} {y : Config}
    (g : Agrees D (phase 2) y) (z : y ≠ phase 2) :
    E 2 J ≤ difference J D (phase 2) y ∧
      (difference J D (phase 2) y = E 2 J ↔ RunBands.best 2 y) :=
  ColumnCriterion.ordinary le_rfl h (fun b => (b rfl).elim) test g z

end Dipolar.SecondSelection
