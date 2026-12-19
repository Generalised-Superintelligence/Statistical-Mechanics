module

public import Dipolar.RunBands

/-!
# Reduction of the remaining ordinary transitions

The same test on two-column changes controls both thermal selection
and the minimizer throughout a band. The tests in this file are
explicit hypotheses on the original interaction.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip (reversal boxAt)
open Dipolar.RunSeries (line)
open Dipolar.StaggeredSelection (zetaThree cube)
open Dipolar.OrdinaryTie (phase read)
open Dipolar.WallProfile (wall)
open Dipolar.FlipEnergy (link)
open Dipolar.OpenHamiltonian (coupling)
open scoped Classical
open Dipolar.RunEnergy (expense U)
open Dipolar.RunEnergy (tail)
open Filter Topology
open Dipolar.RunLength (first E lengths)
open Dipolar.FirstBand (s)
open Dipolar.RunSeparation (Safe)
open Dipolar.BlockCount (density places)
open Dipolar.StripeFrame (chart)
open Dipolar.SingleColumn (vertical)
open Dipolar.RunAnchors (allowed change)
open Dipolar.SpinCutoff (Choice)
open Dipolar.LabelSlope (Labels)
open Dipolar.RunCatalog (moves Cut)
open Dipolar.LabelSlope (rep)
open Real (exp)
open Dipolar.RunActivities (Lists)
open Dipolar.Coexistence (Curve Pattern)
open Thermal.Crossing (separation)
open Dipolar.RunTransfer (location price mult)
namespace Dipolar.ColumnCriterion

def Cutoff (h w : ℕ) := if h = 2 then (if w = 2 then (555:ℝ)/100 else 455/100) else E h (s h)

def Test (h : ℕ) :=
  Cut h (s h) (Cutoff h h) ∧ Cut (h+1) (s h) (Cutoff h (h+1))

variable {h w : ℕ}

theorem safe (a : 2 ≤ h) (b : w = h ∨ w = h+1) :
    Safe w (s h) (Cutoff h w) ∧
    E w (s h) ≤ Cutoff h w ∧ price h < Cutoff h w := by
  by_cases e : h = 2
  · subst h
    rcases b with rfl|rfl
    · refine ⟨RunSeparation.two,?_⟩
      norm_num [price,Cutoff]
      exact ⟨by linarith only [EdgeTwo.single_two],
        by linarith only [EdgeTwo.pair_three]⟩
    refine ⟨RunSeparation.three,?_⟩
    norm_num [price,Cutoff]
    constructor <;> linarith only [EdgeTwo.pair_three]
  rw [Cutoff,ite_eq_right e]
  have l := (RunSeparation.order (by omega : 3 ≤ h)).1
  have k : E w (s h) ≤ E h (s h) := b.elim (fun v => v.symm ▸ le_rfl) (fun v => v.symm ▸ l.le)
  exact ⟨RunSeparation.all (by omega) b,k,l⟩

theorem thermal (a : 2 ≤ h) (v : Test h) :
    (∃ u b J f, Curve h false u b J f ∧ location h J) ∧ FixedExchange.selected h false (h+1) := by
  have l := safe a (.inl rfl)
  have r := safe a (.inr rfl)
  exact RunTransfer.consequence (by omega) ⟨l.1,r.1,v.1,v.2⟩ l.2.2 r.2.2

theorem displacement (v : Test 2) :
    (∃ u b J f, Curve 2 false u b J f ∧ ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ β : ℝ in atTop,
      |exp (β*E 3 (s 2)) * (β*(J β⁻¹ - s 2)) + 2| ≤ C * exp (-(β*r))) ∧
      FixedExchange.selected 2 false 3 := by
  obtain ⟨⟨u,b,J,f,c,r,C,l,t,e⟩,k⟩ := thermal le_rfl v
  refine ⟨⟨u,b,J,f,c,r,C,l,t,?_⟩,k⟩
  simpa [mult,price,EdgeTwo.lengths_three.2] using e

theorem ordinary (a : 2 ≤ w) {J : ℝ} (b : LinePhase.band false J w)
    (l : w ≠ 2 → Test (w-1)) (r : Test w) {D : Finset Site} {y : Config}
    (g : Agrees D (phase w) y) (z : y ≠ phase w) :
    E w J ≤ difference J D (phase w) y ∧
      (difference J D (phase w) y = E w J ↔ RunBands.best w y) := by
  have e := safe a (.inl rfl)
  refine RunBands.minimum a b ?_ (RunBands.from_cut e.1 r.1 e.2.1) g z
  by_cases k : w = 2
  · subst w; exact RunBands.first_two
  have f := safe (by omega : 2 ≤ w-1) (.inr rfl)
  have t := RunBands.from_cut f.1 (l k).2 f.2.1
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ w)] at t

end Dipolar.ColumnCriterion
