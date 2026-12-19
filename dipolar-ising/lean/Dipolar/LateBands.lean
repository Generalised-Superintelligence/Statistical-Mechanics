module

public import Dipolar.LateUpper

/-!
# The part of the zero-field diagram preceding the uniform estimates
-/

@[expose] public section
noncomputable section
open Dipolar.FirstBand Dipolar.StripeTheorem Dipolar.CornerReduction
open Dipolar.LateLower Dipolar.LateUpper

namespace Dipolar.LateBands

variable {h : ℕ} {J : ℝ}

theorem finite (p : 3 ≤ h) (q : h ≤ 31) : Test h := by
  rcases le_or_gt h 21 with a|a
  · exact WiderBands.all_finite p a
  interval_cases h
  · exact width22
  · exact width23
  · exact width24
  · exact width25
  · exact width26
  · exact width27
  · exact width28
  · exact width29
  · exact width30
  · exact width31

theorem crossing (p : 1 ≤ h) (q : h ≤ 31) : Sharp (s h) 0 h := by
  obtain ⟨c,w,k⟩ := cost p (fun i => finite i q)
  exact BandCost.classify (BandCost.chosen p) k w (Or.inl rfl)

theorem through (l : Moments.threshold ≤ J) (r : J ≤ s 31) :
    ∃ h, Sharp J 0 h := by
  rcases le_or_gt J (s 21) with a|a
  · exact WiderBands.through l a
  rcases r.eq_or_lt with e|e
  · subst J
    exact ⟨31,crossing (by decide) le_rfl⟩
  obtain ⟨h,w,b,c⟩ := LinePhase.select (J:=J) (alt:=false) (Or.inl rfl)
  have g : 21 < h := by
    by_contra! z
    exact a.not_ge (c.trans ((Moments.crossing_order false).monotone z))
  have t : h ≤ 31 := by
    by_contra! z
    exact e.not_ge (((Moments.crossing_order false).monotone (by omega : 31 ≤ h-1)).trans
      (b.resolve_left (by omega)))
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero w.ne'
  exact ⟨h+1,CornerReduction.band (by omega) (b.resolve_left (by omega)) c
    (fun i => finite i (by omega)) (fun i => finite i t)⟩

theorem unbounded (c : ∀ h, 32 ≤ h → NodeWindow.Tests h) (l : Moments.threshold ≤ J) :
    ∃ h, Sharp J 0 h := by
  apply CornerReduction.reduce _ l
  intro h p
  rcases le_or_gt h 31 with t|t
  · exact finite p t
  exact NodeWindow.reduce (by omega) (c h t)

end Dipolar.LateBands
