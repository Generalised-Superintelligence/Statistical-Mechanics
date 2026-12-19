module

public import Dipolar.ColumnCriterion

/-!
# Edge runs in both orientations and every translate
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
namespace Dipolar.RunFrame

def move (w : ℕ) (f : Site ≃ Site) (i : Site) (n : ℕ) :=
  pull f (change (phase w) (f i) n)

def spectrum (w : ℕ) (J C : ℝ) (L : ℕ → Prop) :=
  ∀ x, PatternTable.shapes false w x →
    ∃ v a, x = pull (chart v a) (phase w) ∧
    BlockCount.density (allowed w ∘ chart v a) (2/w) ∧
    (∀ i j m n, 0 < m → 0 < n → move w (chart v a) i m = move w (chart v a) j n →
      i = j ∧ m = n) ∧
    ∀ D y, Agrees D x y → y ≠ x →
      (difference J D x y ≤ C ↔
        ∃ i n, allowed w (chart v a i) ∧ L n ∧ y = move w (chart v a) i n ∧
          difference J D x y = U w J n)

variable {w m n : ℕ} {J C : ℝ} {f : Site ≃ Site} {i j : Site}

theorem unique (p : 0 < m) (q : 0 < n) (h : move w f i m = move w f j n) :
    i = j ∧ m = n := by
  have e := congrArg (pull f.symm) h
  unfold move at e
  have z (u : Config) : pull f.symm (pull f u) = u := StripeFrame.cancel f.symm u
  rw [z,z] at e
  obtain ⟨u,v⟩ := RunAnchors.unique p q e
  exact ⟨f.injective u,v⟩

theorem realize (h : Safe w J C) (t : Cut w J C) {L : ℕ → Prop}
    (e : ∀ n, (0 < n ∧ U w J n ≤ C) ↔ L n) : spectrum w J C L := by
  intro x u
  obtain ⟨v,a,hx⟩ := StripeFrame.frame u
  change x = pull (chart v a) (phase w) at hx
  subst x
  refine ⟨v,a,rfl,StripeFrame.frequency (RunAnchors.frequency h.width) v a,
    fun _ _ _ _ => unique,?_⟩
  intro D y g z
  rw [StripeFrame.cost]
  have l := StripeFrame.push _ g
  rw [RunCatalog.through h t l (StripeFrame.different _ z)]
  constructor
  · rintro ⟨i,n,p,q,r,d⟩
    obtain ⟨j,rfl⟩ := (chart v a).surjective i
    exact ⟨j,n,p,(e _).mp ⟨q,d⟩,(StripeFrame.cancel _ _).symm.trans (congrArg (pull _) r),
      RunCatalog.price h.width q p l r _⟩
  rintro ⟨i,n,p,q,rfl,_⟩
  obtain ⟨b,d⟩ := (e n).mpr q
  exact ⟨_,n,p,b,StripeFrame.cancel (chart v a).symm _,d⟩

end Dipolar.RunFrame
