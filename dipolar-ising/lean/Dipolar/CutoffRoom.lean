module

public import Dipolar.EveryCrossing
public import Dipolar.CompactSpectrum

/-!
# Room above the common ordinary cutoff

The initial spectral classification holds through the narrow minimum.
Finiteness of the spectrum below twice the wide minimum gives a strict
buffer without a uniform-in-width gap assumption.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.FirstBand (s)
open Dipolar.OrdinaryTie (phase)
open Dipolar.RunLength (E)
open Dipolar.LabelSlope (rep)
open Dipolar.SpinCutoff (stripePair)
open Dipolar.RunSeparation (Safe)
open Dipolar.RunCatalog (Cut)
open Dipolar.RunTransfer (price Bounds)
open scoped Classical
namespace Dipolar.CutoffRoom

variable {h w : ℕ}

private lemma lower (p : 3 ≤ h) (u : w = h ∨ w = h+1)
    (c : Cut w (s h) (E h (s h))) (D : Finset Site) (x : Config)
    (d : Agrees D (phase w) x) (k : x ≠ phase w) :
    price h ≤ difference (s h) D (phase w) x := by
  have j := (RunSeparation.order p).1
  by_cases m : difference (s h) D (phase w) x ≤ E h (s h)
  · obtain ⟨i,n,a,b,l,_⟩ := (RunCatalog.through (RunSeparation.all p u) c d k).mp m
    rw [RunCatalog.price (by omega) b a d l]
    apply le_trans _ (RunLength.minimum (by omega : 0 < w) b _).1
    exact u.elim (fun e => e.symm ▸ j.le) (fun e => e.symm ▸ le_rfl)
  exact j.le.trans (le_of_not_ge m)

private lemma enlarge (p : 3 ≤ h) (u : w = h ∨ w = h+1)
    (c : Cut w (s h) (E h (s h))) (q : (stripePair h false).Label)
    (e : q.val = phase w) :
    ∃ X, E h (s h) < X ∧ Safe w (s h) X ∧ Cut w (s h) X := by
  have hp : 0 < h := by omega
  have t := RunSeparation.order p
  have l := RunSeparation.large p (.inr rfl)
  have a : 0 < price h := by unfold price; linarith only [l]
  have k : CargoRealization.CostFloor q (price h) := by
    change ∀ D x, Agrees D q.val x → x ≠ q.val → price h ≤ difference (s h) D q.val x
    rw [e]
    exact lower p u c
  obtain ⟨f,Y,b,r⟩ := CompactSpectrum.choose (SpinCutoff.exists_choice hp false)
    a t.1.le t.2
  obtain ⟨Z,z,_,i⟩ := CompactSpectrum.gap r k b
  change ∀ D x, Agrees D q.val x → x ≠ q.val →
    E h (s h) < difference (s h) D q.val x → Z ≤ difference (s h) D q.val x at i
  rw [e] at i
  obtain ⟨X,v,o⟩ := exists_between (lt_min z (RunSeparation.gap p u (s h)))
  obtain ⟨o₁,o₂⟩ := lt_min_iff.mp o
  have j := RunSeparation.large p u
  refine ⟨X,v,⟨by omega,by linarith only [j],by linarith only [j,o₂],?_⟩,?_⟩
  · intro m y
    have g := InteriorField.margin p u y
    constructor <;> linarith only [g,o₂]
  intro A bA cost
  apply c _ bA
  by_contra! y
  have g := SecondBudget.realization w A
  have d : Agrees A (phase w) (SecondBudget.flip w A) :=
    fun j l => not_ne_iff.mp (mt (g j).mp l)
  have ne : SecondBudget.flip w A ≠ phase w := by
    obtain ⟨m,f⟩ := bA
    exact fun z => (g m).mpr f (congrFun z m)
  have v := i A _ d ne
  rw [RunEnergy.energy (by omega : 0 < w) d g] at v
  exact o₁.not_ge ((v y).trans cost)

theorem buffer (p : 3 ≤ h) :
    ∃ X Y, E h (s h) < X ∧ E h (s h) < Y ∧ Bounds h X Y := by
  have t := EveryCrossing.test (by omega : 2 ≤ h)
  simp only [ColumnCriterion.Test,ColumnCriterion.Cutoff,ite_eq_right (by omega : h ≠ 2)] at t
  obtain ⟨X,i,a,b⟩ := enlarge p (.inl rfl) t.1 (rep (by omega) false false) rfl
  obtain ⟨Y,j,c,d⟩ := enlarge p (.inr rfl) t.2 (rep (by omega) false true) rfl
  exact ⟨X,Y,i,j,a,c,b,d⟩

end Dipolar.CutoffRoom
