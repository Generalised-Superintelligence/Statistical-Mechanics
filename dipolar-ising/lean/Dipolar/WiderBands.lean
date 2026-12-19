module

public import Dipolar.WiderChecks
public import Dipolar.FiniteBands

/-!
# Zero-field classification through the twenty-first crossing
-/

@[expose] public section
noncomputable section
open MeasureTheory Dipolar.FiniteCorners Dipolar.StripeTheorem Dipolar.Stationary
open Dipolar.StripeLaw Dipolar.FirstBand Dipolar.CornerReduction
open Dipolar.StripeEnergy (reference)
open Dipolar.PlaneEnergy (energy)

namespace Dipolar.WiderBands

variable {h : ℕ} {J : ℝ}

theorem all_finite (p : 3 ≤ h) (q : h ≤ 21) : Test h := by
  rcases le_or_gt 10 h with a|a
  · exact WiderChecks.between a q
  interval_cases h
  · exact ⟨_,by norm_num,CornerCore.corner square3⟩
  · exact ⟨_,by norm_num,CornerCore.corner square4⟩
  · exact ⟨_,by norm_num,CornerCore.corner square5⟩
  · exact ⟨_,by norm_num,CornerCore.corner square6⟩
  · exact ⟨_,by norm_num,CornerCore.corner square7⟩
  · exact ⟨_,by norm_num,CornerCore.corner square8⟩
  · exact ⟨_,by norm_num,CornerCore.corner square9⟩

theorem crossing (p : 1 ≤ h) (q : h ≤ 21) : Sharp (s h) 0 h := by
  obtain ⟨c,w,k⟩ := cost p (fun i => all_finite i q)
  exact BandCost.classify (BandCost.chosen p) k w (Or.inl rfl)

theorem ties (p : 1 ≤ h) (q : h ≤ 21) :
    ∀ μ : Measure Config, IsProbabilityMeasure μ → Invariant μ →
      reference (s h) h ≤ energy μ (s h) 0 ∧
      (energy μ (s h) 0 = reference (s h) h ↔ ∀ᵐ x ∂μ, width h x ∨ width (h+1) x) := by
  intro μ i inv
  simpa only [FiniteBands.crossing_pattern] using (crossing p q).2.2.2.2 μ i inv

theorem through (l : Moments.threshold ≤ J) (r : J ≤ s 21) :
    ∃ h, Sharp J 0 h := by
  rcases le_or_gt J (s 1) with a|a
  · exact ⟨_,first_uniform l (by linarith) (by norm_num)⟩
  rcases r.eq_or_lt with e|e
  · subst J
    exact ⟨21,crossing (by decide) le_rfl⟩
  obtain ⟨h,w,b,c⟩ := LinePhase.select (J:=J) (alt:=false) (Or.inl rfl)
  have g : 1 < h := by
    by_contra! z
    exact a.not_ge (c.trans ((Moments.crossing_order false).monotone z))
  have t : h ≤ 21 := by
    by_contra! z
    exact e.not_ge (((Moments.crossing_order false).monotone (by omega : 21 ≤ h-1)).trans
      (b.resolve_left (by omega)))
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero w.ne'
  exact ⟨h+1,CornerReduction.band (by omega) (b.resolve_left (by omega)) c
    (fun i => all_finite i (by omega)) (fun i => all_finite i t)⟩

theorem unbounded (c : ∀ h, 22 ≤ h → NodeWindow.Tests h) (l : Moments.threshold ≤ J) :
    ∃ h, Sharp J 0 h := by
  apply CornerReduction.reduce _ l
  intro h p
  rcases le_or_gt h 21 with t|t
  · exact all_finite p t
  exact NodeWindow.reduce (by omega) (c h t)

end Dipolar.WiderBands
