module

public import Dipolar.RunTopology

/-!
# Continuing a finite run in both directions

Absence of a switch at every wall forces all future spacings to agree
with the first one. A finite run through each possible origin then puts
all the one-sided periodic words in one consistent two-sided phase.
-/

@[expose] public section
noncomputable section
open Set Function Dipolar.WallShift Dipolar.WallAverage Dipolar.SpinEnergy
open Dipolar.Orbit Dipolar.LineLaw Dipolar.UniformRun

namespace Dipolar.RunContinuation

variable {Ω : Type*} [MeasurableSpace Ω] {T : Ω ≃ᵐ Ω} {s : Ω → Bool}
  {x : Ω} {P : Ω → Prop} {H : ℕ}

structure Tests (T : Ω ≃ᵐ Ω) (s : Ω → Bool) (P : Ω → Prop) (H : ℕ) : Prop where
  next : ∀ x, P x → P (T x)
  prev : ∀ x, P x → P (T.symm x)
  bounded : ∀ x, P x → 0 < SiteEnergy.atOrigin T s x ∧ SiteEnergy.atOrigin T s x ≤ H
  keep : ∀ x, P x → x ∉ WallSwitch.event T (wall T s) H

omit [MeasurableSpace Ω] in
theorem step {U : Ω → Ω} (u : ∀ x, P x → P (U x)) (p : P x) (n : ℕ) :
    P (U^[n] x) := by
  induction n with
  | zero => exact p
  | succ n ih =>
    rw [iterate_succ_apply']
    exact u _ ih

theorem future (t : Tests T s P H) (p : P x) (b : 0 < returnTime T (wall T s) x)
    (u : returnTime T (wall T s) x ≤ H) :
    regular T s (returnTime T (wall T s) x) x := by
  let τ := nextWall T (wall T s)
  have f (y : Ω) (v : P y) : P (τ y) := step t.next v _
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    exact (WallSwitch.keep (t.keep _ (step f p n)) (ih.symm ▸ b) (by rw [ih]; exact u)).trans ih

theorem forward (t : Tests T s P H) (p : P x) :
    ∃ (k : ℕ) (l : 0 < k) (y : Phase k), x ∈ phase T s l y := by
  obtain ⟨v,u⟩ := t.bounded _ p
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero v.ne'
  have r := (RunTopology.read T.injective _ n).mp (show
    siteLength T (wall T s) (T.symm x) = n+1 from e)
  obtain ⟨j,y,g,a⟩ := mem_iUnion.mp r
  have l : (⇑T)^[j.val+1] y = x := by
    rw [iterate_succ_apply',a,T.apply_symm_apply]
  have m : P y := by
    have z : LeftInverse (⇑T.symm) (⇑T) := T.symm_apply_apply
    have q := step t.prev p (j.val+1)
    rwa [← l,z.iterate] at q
  have b := returnTime_on_piece g
  have k : 0 < returnTime T (wall T s) y := by rw [b]; omega
  have f := advance (from_wall k (future t m k (b.trans_le (e.symm.trans_le u)))) (j.val+1)
  rw [l] at f
  exact ⟨_,k,_,f⟩

theorem both (t : Tests T s P H) (p : P x) : supported T s (fun _ => True) x := by
  obtain ⟨k,l,y,u⟩ := forward t p
  refine ⟨k,l,y,trivial,fun j => ?_⟩
  obtain ⟨_,_,_,q⟩ := forward t (step t.prev p j)
  exact consistent u q

end Dipolar.RunContinuation
