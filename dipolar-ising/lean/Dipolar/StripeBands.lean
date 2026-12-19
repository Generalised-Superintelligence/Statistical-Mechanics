module

public import Dipolar.BandCost

/-!
# Sufficient tests for the unbounded sequence of stripe widths

At a given crossing there are two tests for zero field and one more
for field stability. Each test is a scalar inequality. The inference
from them to arbitrary samples and the complete stationary equality
case has no finite-volume or periodicity hypothesis.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open Dipolar.FirstBand Dipolar.CrossingCost Dipolar.TriangleLift
open Dipolar.BandCost Dipolar.StripeTheorem Dipolar.Diagonal

namespace Dipolar.StripeBands

def ZeroTest (h : ℕ) := ∃ b, Lift h b ∧ Corner h b (1/2000)
def FieldTest (h : ℕ) := ∃ b, Lift h b ∧ Corner h b (1/2000) ∧ Stable h b (slope h)
def strength (h : ℕ) : ℝ := if h = 1 then 1/16000 else 1/2000

variable {h : ℕ} {J B : ℝ}

theorem zero_cost (w : 1 ≤ h) (q : 2 ≤ h → ZeroTest h) :
    Cost h (strength h) 0 := by
  rw [strength]
  split
  · subst h
    exact weaken CrossingCost.first le_rfl (by norm_num)
  · obtain ⟨_,l,a⟩ := q (by omega)
    exact BandCost.zero l a (by norm_num)

theorem field_cost (w : 1 ≤ h) (q : 2 ≤ h → FieldTest h) :
    Cost h (strength h) (field h) := by
  rw [strength]
  split
  · subst h
    exact weaken CrossingCost.first le_rfl (by norm_num [field,mid])
  · obtain ⟨_,l,a,t⟩ := q (by omega)
    exact certificate l a t

theorem at_zero (w : 1 ≤ h) (l : s h ≤ J) (r : J ≤ s (h+1))
    (i : 2 ≤ h → ZeroTest h) (j : ZeroTest (h+1)) : Sharp J 0 (h+1) := by
  have t : strength h ≤ strength (h+1) := by
    simp only [strength,ite_eq_right (by omega : h+1 ≠ 1)]
    split <;> norm_num
  exact complete_band w l r (zero_cost w i)
    (weaken (zero_cost (by omega) (fun _ => j)) t le_rfl)
    (by unfold strength;split <;> norm_num) (Or.inl rfl)

theorem penalizes (w : 1 ≤ h) (l : s h ≤ J) (r : J ≤ s (h+1))
    (i : 2 ≤ h → FieldTest h) (j : FieldTest (h+1)) :
    Penalizes J (h+1) (strength h) (field (h+1)) := by
  have t : strength h ≤ strength (h+1) := by
    simp only [strength,ite_eq_right (by omega : h+1 ≠ 1)]
    split <;> norm_num
  exact BandCost.band w l r (weaken (field_cost w i) le_rfl (decreasing w))
    (weaken (field_cost (by omega) (fun _ => j)) t le_rfl)

theorem in_field (w : 1 ≤ h) (l : s h ≤ J) (r : J ≤ s (h+1))
    (i : 2 ≤ h → FieldTest h) (j : FieldTest (h+1)) (k : |B| < field (h+1)) :
    Sharp J B (h+1) :=
  classify ⟨Nat.succ_pos h,Or.inr l,r⟩ (penalizes w l r i j)
    (by unfold strength;split <;> norm_num) (Or.inr k)

theorem reduce (i : ∀ h, 2 ≤ h → ZeroTest h) (l : Moments.threshold ≤ J) :
    ∃ h, Sharp J 0 h := by
  by_cases r : J ≤ s 1 + 34/100
  · exact ⟨_,first_uniform l r (by norm_num)⟩
  obtain ⟨h,w,a,c⟩ := LinePhase.select (J := J) (alt := false) (Or.inl rfl)
  have d : 1 < h := by
    by_contra! k
    have t : J ≤ s 1 := c.trans ((Moments.crossing_order false).monotone k)
    exact r (by linarith)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  exact ⟨k+1,at_zero (by omega : 1 ≤ k) (a.resolve_left (by omega)) c (i k) (i _ d)⟩

end Dipolar.StripeBands
