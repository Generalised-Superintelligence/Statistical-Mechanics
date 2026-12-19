module

public import Dipolar.RunAnchors

/-!
# A finite list of possible excitation lengths

A discrete gap follows from divergence with length. It needs no
assumption on ties between different lengths.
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
namespace Dipolar.RunCatalog

def Cut (w : ℕ) (J C : ℝ) :=
  ∀ A : Finset Site, A.Nonempty → expense w J A ≤ C → vertical A

def moves (S : Finset ℕ) (x : Config) (a : Site) (k : S) := change x a k.val
def positive (S : Finset ℕ) := ∀ n ∈ S, 0 < n

variable {w n : ℕ} {J C X : ℝ} {S : Finset ℕ} {a : Site} {x y : Config} {D : Finset Site}

theorem support (g : Agrees D x y) (z : y ≠ x) :
    ∃ A : Finset Site, reversal x y A ∧ A.Nonempty := by
  let A := D.filter fun i => y i ≠ x i
  have b : reversal x y A := by
    intro i
    rw [show i ∈ A ↔ _ from mem_filter]
    exact ⟨fun k => ⟨by_contra fun w => k (g _ w),k⟩,And.right⟩
  refine ⟨A,b,?_⟩
  by_contra t
  exact z (funext fun i => not_ne_iff.mp fun w => t ⟨i,(b i).mp w⟩)

theorem price (b : 2 ≤ w) (p : 0 < n) (l : allowed w a) (g : Agrees D (phase w) y)
    (e : y = change (phase w) a n) (J : ℝ) : difference J D (phase w) y = U w J n := by
  subst y
  have r : reversal (phase w) (change (phase w) a n) (boxAt a 1 n) := fun _ => RunAnchors.different
  rw [RunEnergy.energy (by omega : 0 < w) g r,RunEnergy.edge b l p]

theorem through (h : Safe w J C) (t : Cut w J C) (g : Agrees D (phase w) y)
    (z : y ≠ phase w) :
    difference J D (phase w) y ≤ C ↔
      ∃ a n, allowed w a ∧ 0 < n ∧ y = change (phase w) a n ∧ U w J n ≤ C := by
  constructor
  · intro b
    obtain ⟨A,f,r⟩ := support g z
    have p : 0 < w := lt_of_lt_of_le (by decide : 0 < 2) h.width
    rw [RunEnergy.energy p g f] at b
    obtain ⟨a,n,v,l,rfl,j⟩ := (SingleColumn.through h (t _ r b) r).mp b
    exact ⟨a,n,l,v,RunAnchors.equal f,j⟩
  rintro ⟨a,n,l,v,e,j⟩
  rwa [price h.width v l g e]

theorem reach (x : Config) (a : Site) (n : ℕ) (P : Site → Prop) (b : P a)
    (e : ∀ i j, P i → GridPotential.close i j → change x a n j ≠ x j → P j) :
    ∀ i, change x a n i ≠ x i → P i := by
  have k (r : ℕ) (l : r < n) : P (a.1,a.2+r) := by
    induction r with
    | zero => simpa using b
    | succ r ih =>
      apply e _ _ (ih (by omega))
      · rw [GridPotential.coord]; dsimp;omega
      · rw [RunAnchors.different,RunEnergy.mem]; dsimp;omega
  intro i v
  rw [RunAnchors.different,RunEnergy.mem] at v
  rw [show i = (a.1,a.2+↑(i.2-a.2).toNat) by ext <;> dsimp <;> omega]
  exact k _ (by omega)

theorem shape (p : positive S) : LocalFamily.Shape (moves S) := by
  refine ⟨fun x a k => RunAnchors.different.mpr (RunAnchors.anchor (p _ k.2) a),
    ⟨S.sup id,?_⟩,fun x a k P b e => reach x a k.val P b e,?_⟩
  · intro x a k i e
    have v := RunEnergy.mem.mp (RunAnchors.different.mp e)
    have l : k.val ≤ S.sup id := le_sup (f := id) k.2
    simp only [SpinWindow.inside,Prod.fst_sub,Prod.snd_sub]
    omega
  intro x a b k l e
  obtain ⟨u,v⟩ := RunAnchors.unique (p _ k.2) (p _ l.2) e
  exact ⟨u,Subtype.ext v⟩

theorem gap (a : 0 < w) (J X : ℝ) :
    ∃ Y, X < Y ∧ ∀ n, 0 < n → U w J n < Y → U w J n ≤ X := by
  let T := (RunSeparation.finite a J (X+1)).toFinset.filter (fun n => X < U w J n)
  have k (n : ℕ) : n ∈ T ↔ (0 < n ∧ U w J n ≤ X+1) ∧ X < U w J n := by
    simp [T]
  by_cases e : T.Nonempty
  · obtain ⟨m,h,g⟩ := exists_min_image T (U w J) e
    obtain ⟨⟨_,u⟩,l⟩ := (k m).mp h
    exact ⟨_,l,fun n p r => le_of_not_gt fun d => r.not_ge (g _ ((k n).mpr ⟨⟨p,r.le.trans u⟩,d⟩))⟩
  exact ⟨X+1,by linarith,fun n p r => le_of_not_gt fun d =>
    e ⟨n,(k n).mpr ⟨⟨p,r.le⟩,d⟩⟩⟩

end Dipolar.RunCatalog
