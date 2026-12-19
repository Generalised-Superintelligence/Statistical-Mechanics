module

public import Dipolar.EveryCrossing
public import Dipolar.NeelDiagram
public import Dipolar.AxialRight
public import Dipolar.StaggeredBands

/-!
# The lowest nonempty finite changes of every optimal periodic pattern
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.StripeFrame (chart pull region)
open Dipolar.PatternTable (shapes listed)
open Dipolar.Moments (threshold)
open Dipolar.FirstBand (s)
open Dipolar.LinePhase (band)
open Dipolar.LimitStripe (base)
open Dipolar.RunLength (E)
open scoped Classical
namespace Dipolar.ExcitationDiagram

/-- The lower bound, all equality cases and a witness of attainment. -/
structure Lowest (J : ℝ) (x : Config) (e : ℝ) (wins : Config → Prop) : Prop where
  minimum : ∀ {D : Finset Site} {y : Config}, Agrees D x y → y ≠ x →
    e ≤ difference J D x y ∧ (difference J D x y = e ↔ wins y)
  attained : ∃ D y, Agrees D x y ∧ y ≠ x ∧ difference J D x y = e

def background (t : Bool) (w : ℕ) : Config :=
  if t then TiedBackground.phase w else if w = 1 then base else OrdinaryTie.phase w

def level (t : Bool) (w : ℕ) (J : ℝ) : ℝ :=
  if t then (if w = 1 then NeelDiagram.level J else StaggeredSelection.barrier w)
  else if w = 1 then AxialBand.level J else E w J

def winner (t : Bool) (w : ℕ) (J : ℝ) : Config → Prop :=
  if t then (if w = 1 then NeelDiagram.winner J else StaggeredBands.square w)
  else if w = 1 then AxialBand.winner J else RunBands.best w

variable {x y : Config} {J e : ℝ} {wins : Config → Prop} {w : ℕ} {t : Bool}

theorem Lowest.move (d : Lowest J x e wins) (v : Bool) (a : Site) :
    Lowest J (pull (chart v a) x) e (fun y => wins (pull (chart v a).symm y)) := by
  constructor
  · intro D y g z
    rw [StripeFrame.cost]
    exact d.minimum (StripeFrame.push _ g) (StripeFrame.different _ z)
  obtain ⟨D,y,g,z,u⟩ := d.attained
  let f := chart v a
  refine ⟨region f.symm D,pull f y,?_,?_,?_⟩
  · intro i k
    have p : f i ∉ D := fun l => k (by simpa using (StripeFrame.mem f.symm).mpr l)
    exact g _ p
  · intro k
    exact z ((StripeFrame.cancel f.symm y).symm.trans ((congrArg (pull f.symm) k).trans
      (StripeFrame.cancel f.symm x)))
  · have r : region f (region f.symm D) = D := by
      ext i
      obtain ⟨j,rfl⟩ := f.surjective i
      rw [StripeFrame.mem]
      simpa using (StripeFrame.mem (D:=D) (i:=f j) f.symm)
    have l : pull f.symm (pull f y) = y := StripeFrame.cancel f.symm y
    rw [StripeFrame.cost,r,l,u]

theorem canonical (p : band t J w) (a : t = false → threshold ≤ J) :
    Lowest J (background t w) (level t w J) (winner t w J) := by
  have k := p.1
  cases t
  · by_cases b : w = 1
    · subst w
      exact ⟨AxialRight.minimum (a rfl) p.2.2,AxialBand.attained J⟩
    simp only [background,level,winner,Bool.false_eq_true,ite_false,ite_eq_right b]
    exact ⟨EveryCrossing.ordinary (by omega) p,RunBands.starts (by omega) J⟩
  by_cases b : w = 1
  · subst w
    exact ⟨NeelDiagram.minimum p.2.2,NeelDiagram.attained J⟩
  simp only [background,level,winner,ite_true,ite_eq_right b]
  exact ⟨StaggeredBands.minimum (by omega) p,StaggeredBands.attained (by omega) J⟩

theorem unit (v : Bool) (a : Site) :
    pull (chart v a) (OrdinaryTie.phase 1) = pull (chart (!v) a) base := by
  funext i
  have h (j k : ℤ) : OrdinaryTie.phase 1 (j,k) = base (k,j) := by
    have b := (OrdinaryTie.read (by decide : 0 < 1) j k).trans
      ((TiedBackground.one j).trans (LimitStripe.read k j).symm)
    unfold spin at b
    cases p : OrdinaryTie.phase 1 (j,k) <;> cases q : base (k,j) <;>
      first | rfl | norm_num [p,q] at b
  cases v
  · exact h (i+a).1 (i+a).2
  exact h (i+a).2 (i+a).1

theorem frame (p : shapes t w x) : ∃ v a, x = pull (chart v a) (background t w) := by
  obtain ⟨v,a,rfl⟩ := StripeFrame.frame p
  cases t
  · by_cases b : w = 1
    · subst w;exact ⟨!v,a,unit v a⟩
    exact ⟨v,a,by simp [background,b,OrdinaryTie.phase]⟩
  exact ⟨v,a,rfl⟩

theorem row (p : band t J w) (a : t = false → threshold ≤ J) (b : shapes t w x) :
    ∃ v u, x = pull (chart v u) (background t w) ∧
      Lowest J x (level t w J) (fun y => winner t w J (pull (chart v u).symm y)) := by
  obtain ⟨v,u,rfl⟩ := frame b
  exact ⟨v,u,rfl,(canonical p a).move v u⟩

/-- The four rows of Theorem 7, including ties between shapes, ties between
    backgrounds and the accumulation exchange. -/
theorem theorem_seven (p : listed J x) :
    ∃ t w, t = decide (J < threshold) ∧ band t J w ∧
      ∃ v u, x = pull (chart v u) (background t w) ∧
        Lowest J x (level t w J) (fun y => winner t w J (pull (chart v u).symm y)) := by
  obtain ⟨w,k,b⟩ := p
  exact ⟨_,w,rfl,k,row k (by simp) b⟩

end Dipolar.ExcitationDiagram
