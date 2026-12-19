module

public import Dipolar.AllTails
public import Dipolar.SecondTransition

/-!
# A single Fourier inequality suffices at each remaining crossing

The corner constant can depend on h and can tend to zero. Only the
minimum at the two ends of a single exchange interval enters its proof.
-/

@[expose] public section
noncomputable section
open Dipolar.CrossingCost Dipolar.BandCost Dipolar.FirstBand
open Dipolar.StripeTheorem Dipolar.Diagonal

namespace Dipolar.CornerReduction

def Test (h : ℕ) := ∃ c : ℝ, 0 < c ∧ Corner h (TriangleLift.split h) c

variable {h : ℕ} {J : ℝ}

theorem lift (w : 1 ≤ h) : Lift h (TriangleLift.split h) :=
  ⟨w,TriangleLift.legal h,AllTails.dominates h⟩

theorem field_test (w : 1 ≤ h) (z : Corner h (TriangleLift.split h) (1/2000))
    (p : Stable h (TriangleLift.split h) (slope h)) : StripeBands.FieldTest h :=
  ⟨_,lift w,z,p⟩

theorem cost (w : 1 ≤ h) (a : 3 ≤ h → Test h) : ∃ c : ℝ, 0 < c ∧ Cost h c 0 := by
  by_cases b : h = 1
  · subst h
    exact ⟨1/16000,by norm_num,weaken CrossingCost.first le_rfl (by norm_num)⟩
  have t : Test h := by
    by_cases u : h = 2
    · subst h
      exact ⟨_,by norm_num,SecondTransition.corner⟩
    exact a (by omega)
  obtain ⟨c,d,k⟩ := t
  exact ⟨c,d,BandCost.zero (lift w) k d.le⟩

theorem band (w : 1 ≤ h) (l : s h ≤ J) (r : J ≤ s (h+1))
    (i : 3 ≤ h → Test h) (j : 3 ≤ h+1 → Test (h+1)) : Sharp J 0 (h+1) := by
  obtain ⟨a,p,u⟩ := cost w i
  obtain ⟨b,q,v⟩ := cost (Nat.succ_pos _) j
  exact complete_band w l r (weaken u (min_le_left a b) le_rfl)
    (weaken v (min_le_right a b) le_rfl) (lt_min p q) (Or.inl rfl)

theorem reduce (k : ∀ h, 3 ≤ h → Test h) (l : Moments.threshold ≤ J) :
    ∃ h, Sharp J 0 h := by
  rcases le_total J (s 1) with t|t
  · exact ⟨_,first_uniform l (by linarith) (by norm_num)⟩
  by_cases e : J = s 1
  · exact ⟨_,first_uniform l (by linarith) (by norm_num)⟩
  obtain ⟨h,w,a,c⟩ := LinePhase.select (J := J) (alt := false) (Or.inl rfl)
  have d : 1 < h := by
    by_contra! q
    exact e (le_antisymm (c.trans ((Moments.crossing_order false).monotone q)) t)
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  exact ⟨h+1,band (by omega) (a.resolve_left (by omega)) c (k h) (k _)⟩

end Dipolar.CornerReduction
