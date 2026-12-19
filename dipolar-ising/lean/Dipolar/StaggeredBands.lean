module

public import Dipolar.FlipSlope

/-!
# The cheapest change throughout each finite staggered band

For a fixed background and a fixed change the energy difference is
affine in the exchange. The wall square has constant cost, and at
both endpoints every competing change is strictly more expensive.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip Dipolar.Corners Dipolar.StrongPlaquette
open Dipolar.TiedBackground (phase)
open Dipolar.GibbsStability (exchange)
open scoped Classical
open Dipolar.BlockDefect (patch)
open Dipolar.WallIsolation (anchor)
open Dipolar.WallSpectrum (energy)
namespace Dipolar.StaggeredBands

def square (w : ℕ) (y : Config) :=
  ∃ i, anchor w i ∧ y = BlockDefect.flip (phase w) i

variable {w : ℕ} {J : ℝ} {D : Finset Site} {y : Config}

theorem equal (p : 2 ≤ w) (v : square w y) (g : Agrees D (phase w) y) (J : ℝ) :
    difference J D (phase w) y = energy w := by
  obtain ⟨i,k,rfl⟩ := v
  have f : reversal (phase w) (BlockDefect.flip (phase w) i) (patch i) :=
    fun _ => BlockDefect.different
  exact WallSpectrum.square p J k g f

theorem left (p : 2 ≤ w) (g : Agrees D (phase w) y) (z : y ≠ phase w)
    (v : ¬ square w y) : energy w < difference (exchange true (w-1)) D (phase w) y := by
  by_cases e : w = 2
  · subst w
    have l : ¬∃ i, BlockCount.oddColumn i ∧ y = BlockDefect.flip (phase 2) i := by
      rintro ⟨i,k,u⟩
      exact v ⟨i,by simpa [anchor,WallProfile.right,BlockCount.oddColumn] using k,u⟩
    have h := (FirstExcitation.isolated (h := 2) (.inr rfl) FirstExcitation.two).2 D y g z l
    exact (WallSpectrum.upper p).trans_lt ((lt_add_of_pos_right _ FirstExcitation.positive).trans_le h)
  have h := WallIsolation.gap (by omega : 2 ≤ w-1)
    (Or.inr (by omega : w = w-1+1)) g z v
  linarith only [h]

theorem right (p : 2 ≤ w) (g : Agrees D (phase w) y) (z : y ≠ phase w)
    (v : ¬ square w y) : energy w < difference (exchange true w) D (phase w) y := by
  linarith only [WallIsolation.gap p (Or.inl rfl) g z v]

theorem minimum (p : 2 ≤ w) (k : LinePhase.band true J w)
    (g : Agrees D (phase w) y) (z : y ≠ phase w) :
    StaggeredSelection.barrier w ≤ difference J D (phase w) y ∧
    (difference J D (phase w) y = StaggeredSelection.barrier w ↔ square w y) := by
  rw [← StaggeredSelection.formula]
  by_cases e : square w y
  · rw [equal p e g]
    exact ⟨le_rfl,iff_of_true rfl e⟩
  have a : exchange true (w-1) ≤ J := k.2.1.resolve_left (by omega)
  have b : J ≤ exchange true w := k.2.2
  have h := (FlipSlope.between D (phase w) y a b).elim
    (fun t => (left p g z e).trans_le t) (fun t => (right p g z e).trans_le t)
  exact ⟨h.le,iff_of_false h.ne' e⟩

theorem attained (p : 2 ≤ w) (J : ℝ) :
    ∃ D y, Agrees D (phase w) y ∧ y ≠ phase w ∧
      difference J D (phase w) y = StaggeredSelection.barrier w := by
  let i : Site := ((w:ℤ)-1,0)
  have e : anchor w i := Int.emod_eq_of_lt (by dsimp [i]; omega) (by dsimp [i]; omega)
  have f : reversal (phase w) (BlockDefect.flip (phase w) i) (patch i) :=
    fun _ => BlockDefect.different
  have g : Agrees (patch i) (phase w) (BlockDefect.flip (phase w) i) :=
    fun j s => not_ne_iff.mp (mt (f j).mp s)
  refine ⟨patch i,_,g,fun t => (f i).mpr (BlockDefect.anchor _) (congrFun t i),?_⟩
  rw [← StaggeredSelection.formula]
  exact equal p ⟨i,e,rfl⟩ g J

end Dipolar.StaggeredBands
