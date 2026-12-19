module

public import Dipolar.RunTransfer

/-!
# Ordinary bands reduce to their two endpoints

All edge runs have slope four in the exchange. Subtract that
common slope before comparing other finite changes. At the left
end of the width-two band the first crossing supplies the result.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip (reversal boxAt)
open Dipolar.RunSeries (line)
open Dipolar.RunSite (price)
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
namespace Dipolar.RunBands

def best (w : ℕ) (y : Config) :=
  ∃ a n, allowed w a ∧ n ∈ lengths w ∧ y = change (phase w) a n

def endpoint (w : ℕ) (J : ℝ) :=
  ∀ D y, Agrees D (phase w) y → y ≠ phase w → ¬ best w y → E w J < difference J D (phase w) y

variable {w h n : ℕ} {D : Finset Site} {y : Config} {J C : ℝ}

theorem exact_cost (p : 2 ≤ w) (v : best w y) (g : Agrees D (phase w) y) (J : ℝ) :
    difference J D (phase w) y = E w J := by
  obtain ⟨a,n,l,u,e⟩ := v
  have t : 0 < w := by omega
  have b := ((RunActivities.least t J) n).mp u
  rw [RunCatalog.price p b.1 l g e]
  exact le_antisymm b.2 (RunLength.minimum t b.1 J).1

theorem starts (p : 2 ≤ w) (J : ℝ) :
    ∃ D y, Agrees D (phase w) y ∧ y ≠ phase w ∧ difference J D (phase w) y = E w J := by
  let a : Site := (0,0)
  let n := first w
  have g := RunLength.positive w
  have v : best w (change (phase w) a n) := by
    have e : allowed w a := Or.inl (Int.zero_emod _)
    exact ⟨a,n,e,(RunLength.minimum (by omega : 0 < w) g J).2.mp rfl,rfl⟩
  have b : Agrees (boxAt a 1 n) (phase w) (change (phase w) a n) :=
    fun _ u => not_ne_iff.mp (mt RunAnchors.different.mp u)
  exact ⟨_,_,b,fun h => RunAnchors.different.mpr (RunAnchors.anchor g a) (congrFun h a),
    exact_cost p v b J⟩

theorem from_cut (v : Safe w J C) (t : Cut w J C) (e : E w J ≤ C) : endpoint w J := by
  intro D y g z r
  by_contra! l
  obtain ⟨a,n,b,p,k,_⟩ := (RunCatalog.through v t g z).mp (l.trans e)
  rw [RunCatalog.price v.width p b g k] at l
  have m : 0 < w := lt_of_lt_of_le (by decide : 0 < 2) v.width
  exact r ⟨a,n,b,((RunActivities.least m J) n).mpr ⟨p,l⟩,k⟩

theorem from_first : E 2 (s 1) = LimitEnergy.spinCost := by
  have a : allowed 2 (0,0) := Or.inl (Int.zero_emod _)
  have r : reversal (phase 2) (change (phase 2) (0,0) 1) {(0,0)} := by
    rw [← ExitCount.singleton]
    exact fun _ => RunAnchors.different
  have l : Agrees {(0,0)} (phase 2) (change (phase 2) (0,0) 1) :=
    fun i k => not_ne_iff.mp (mt (r i).mp k)
  have t := OrdinarySpectrum.one (.inr rfl) l r
  rw [RunCatalog.price (by decide) (by decide) a l rfl] at t
  rw [E,EdgeTwo.lengths_two.1,t]

theorem first_two : endpoint 2 (s 1) := by
  intro D y g z k
  rw [from_first]
  by_contra! e
  obtain ⟨a,j,_,f,t⟩ := (OrdinarySpectrum.spectrum (.inr rfl) g z).mp
    (by linarith only [e,OrdinarySpectrum.order])
  cases j with
  | none =>
    have l : allowed 2 a := by unfold allowed wall WallProfile.right; norm_num;omega
    apply k
    refine ⟨a,1,l,by rw [EdgeTwo.lengths_two.2];simp,?_⟩
    rw [f]
    apply RunAnchors.equal
    rw [ExitCount.singleton]
    exact fun _ => OrdinaryShapes.different
  | some u =>
    rw [OrdinarySpectrum.level] at t
    linarith only [t,e,OrdinarySpectrum.order]

theorem minimum (p : 2 ≤ w) (k : LinePhase.band false J w)
    (l : endpoint w (s (w-1))) (r : endpoint w (s w))
    (g : Agrees D (phase w) y) (z : y ≠ phase w) :
    E w J ≤ difference J D (phase w) y ∧
      (difference J D (phase w) y = E w J ↔ best w y) := by
  by_cases e : best w y
  · rw [exact_cost p e g]
    exact ⟨le_rfl,iff_of_true rfl e⟩
  have a : s (w-1) ≤ J := k.2.1.resolve_left (by omega)
  have b : J ≤ s w := k.2.2
  have u (K : ℝ) : E w J - E w K = 4*(J-K) := RunLength.increment ..
  have d : E w J < difference J D (phase w) y := by
    rcases FlipSlope.split D (phase w) y a b 4 with j|j
    · linarith only [j,l D y g z e,u (s (w-1))]
    linarith only [j,r D y g z e,u (s w)]
  exact ⟨d.le,iff_of_false d.ne' e⟩

end Dipolar.RunBands
