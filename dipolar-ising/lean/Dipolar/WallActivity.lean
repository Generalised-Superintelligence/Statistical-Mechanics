module

public import Dipolar.ExceptionalHeights
public import Dipolar.SecondActivity

/-!
# The two checkerboard wall activities with multiplicities
-/

@[expose] public section
noncomputable section
open Real Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip Dipolar.TiedBackground Dipolar.PatternTable Dipolar.WallProfile
open Dipolar.WallSpectrum (energy rate)
open Dipolar.GibbsStability (exchange)
open Dipolar.WallIsolation (anchor)
open Dipolar.SixSpin (price)
open scoped Classical
open Dipolar.WallShapes (level)
open Dipolar.SpinCutoff (Choice)
open Dipolar.LabelSlope (Labels rep)
open Dipolar.CheckerSelection (cost)
namespace Dipolar.WallActivity

variable {h w : ℕ} {A Y : ℝ} {q : Labels h true}

def first (w : ℕ) (β : ℝ) := 1/w * exp (-(β*energy w))
def next (w : ℕ) (J β : ℝ) := 1/w * exp (-(β*price w J))

private theorem data {ι : Type} [Fintype ι] {f : ι → Bool} (i : Function.Injective f)
    (b : 2 ≤ h) (v : w = h ∨ w = h+1) (p : q.val = phase w)
    (z : 0 ≤ A) (d : A ≤ energy w) (o : A ≤ Y)
    (l : ∀ D y, Agrees D (phase w) y → y ≠ phase w →
      difference (exchange true h) D (phase w) y < Y →
      ∃ k a, anchor w a ∧ y = WallShapes.flip (phase w) a (f k)) (c : Choice h true) :
    EnergyList.Data c q A Y (LocalSpectrum.weight (fun _ : ι => 1/w)
      (fun k => level w (exchange true h) (f k))) := by
  have a : 0 < w := by omega
  apply LocalSpectrum.data (F := fun x u k => WallShapes.flip x u (f k))
    (P := fun _ => anchor w)
  rw [p]
  refine ⟨WallShapes.shape i,z,o,?_,fun _ => WallIsolation.frequency a,fun _ => by positivity,
    fun D y g k u t e => WallShapes.evaluate (by omega) _ t g e,l⟩
  intro k
  unfold level
  split
  · linarith only [SixBounds.gap a b,d]
  · exact d

theorem one (b : 2 ≤ h) (v : w = h ∨ w = h+1) (p : q.val = phase w)
    (z : 0 ≤ A) (d : A ≤ energy w) (o : A ≤ Y) (r : Y ≤ energy w + 46/1000)
    (c : Choice h true) : EnergyList.Data c q A Y (first w) := by
  have u : first w = LocalSpectrum.weight (fun _ : Unit => 1/w)
      (fun _ => level w (exchange true h) false) := by
    ext β
    simp [first,LocalSpectrum.weight,level]
  rw [u]
  apply data (f := fun _ : Unit => false) (fun _ _ _ => Subsingleton.elim ..) b v p z d o
  intro D y g j l
  by_cases e : ∃ i : Site, anchor w i ∧ y = BlockDefect.flip (phase w) i
  · obtain ⟨a,k,e⟩ := e
    exact ⟨(),a,k,by rw [WallShapes.square,e]⟩
  exact False.elim ((l.trans_le r).not_ge (WallIsolation.gap b v g j e).le)

theorem both (b : 2 ≤ h) (v : w = h ∨ w = h+1) (p : q.val = phase w)
    (z : 0 ≤ A) (d : A ≤ energy w) (o : A ≤ Y)
    (r : Y ≤ cost + 46/1000) (t : Y ≤ energy w + 2*rate w (exchange true h))
    (c : Choice h true) :
    EnergyList.Data c q A Y (fun β => first w β + next w (exchange true h) β) := by
  have u : (fun β => first w β + next w (exchange true h) β) =
      LocalSpectrum.weight (fun _ : Bool => 1/w) (level w (exchange true h)) := by
    ext β
    simp [first,next,LocalSpectrum.weight,level,add_comm]
  rw [u]
  exact data (f := id) Function.injective_id b v p z d o
    (fun _ _ g j l => ExceptionalHeights.through b v r t g j l) c

theorem two_levels (a : 3 ≤ w) (b : 2 ≤ h) (v : w = h ∨ w = h+1) (p : q.val = phase w)
    (c : Choice h true) :
    EnergyList.Data c q (energy w) (price w (exchange true h) + 7/1000)
      (fun β => first w β + next w (exchange true h) β) := by
  have r : 0 < w := by omega
  exact both b v p (by linarith only [SixBounds.lower r]) le_rfl
    (by linarith only [SixBounds.gap r b]) (SixBounds.below_thin a (by omega : 0 < h)).le
      (SixBounds.below_tall r b).le c

end Dipolar.WallActivity
