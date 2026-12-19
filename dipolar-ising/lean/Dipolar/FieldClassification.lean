module

public import Dipolar.FieldWidth
public import Dipolar.LateBands
public import Dipolar.ClosedReference

/-!
# Stability of the minimizing stripes in an applied field

We use two endpoint costs at a time. Their corner constants need only
be positive, so the bound on the applied field does not deteriorate
when the corner penalty is small.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Dipolar.Diagonal Dipolar.FirstBand
open Dipolar.StripeTheorem Dipolar.StripeBands Dipolar.FieldTests
open Dipolar.WiderChecks Dipolar.LateLower Dipolar.LateUpper
open Dipolar.BandCost Dipolar.BoundaryError Dipolar.OpenHamiltonian
open Dipolar.StripeEnergy (reference)
open Dipolar.Stationary
open Dipolar.PlaneEnergy (energy)

namespace Dipolar.FieldClassification

variable {J B : ℝ} {h : ℕ}

theorem strong (w : 10 ≤ h) : Strong h := by
  rcases le_or_gt 32 h with a|a
  · exact FieldWidth.broad ClosedReference.certified a
  interval_cases h
  · exact margin10
  · exact margin11
  · exact margin12
  · exact margin13
  · exact margin14
  · exact margin15
  · exact margin16
  · exact margin17
  · exact margin18
  · exact margin19
  · exact margin20
  · exact margin21
  · exact margin22
  · exact margin23
  · exact margin24
  · exact margin25
  · exact margin26
  · exact margin27
  · exact margin28
  · exact margin29
  · exact margin30
  · exact margin31

theorem cost (w : 1 ≤ h) : ∃ c : ℝ, 0 < c ∧ CrossingCost.Cost h c (field h) := by
  rcases le_or_gt 10 h with a|a
  · exact ⟨_,NodeComparison.positive (by omega),FieldAssembly.cost a (strong a)⟩
  exact ⟨_,by unfold strength;split <;> norm_num,field_cost w
    (fun i => FiniteBands.nine h i (by omega))⟩

theorem penalizes (w : 1 ≤ h) (l : s h ≤ J) (r : J ≤ s (h+1)) :
    ∃ c : ℝ, 0 < c ∧ Penalizes J (h+1) c (field (h+1)) := by
  obtain ⟨a,p,u⟩ := cost w
  obtain ⟨b,q,v⟩ := cost (Nat.succ_pos h)
  exact ⟨min a b,lt_min p q,BandCost.band w l r
    (weaken u (min_le_left _ _) (decreasing w)) (weaken v (min_le_right _ _) le_rfl)⟩

theorem endpoint (w : 1 ≤ h) (k : |B| < field h) : Sharp (s h) B h := by
  obtain ⟨c,p,u⟩ := cost w
  exact classify (chosen w) u p (Or.inr k)

theorem band (w : 1 ≤ h) (l : s h ≤ J) (r : J ≤ s (h+1))
    (k : |B| < field (h+1)) : Sharp J B (h+1) := by
  obtain ⟨c,p,u⟩ := penalizes w l r
  exact classify ⟨Nat.succ_pos h,Or.inr l,r⟩ u p (Or.inr k)

theorem closed (w : 1 ≤ h) (l : s h ≤ J) (r : J ≤ s (h+1))
    (k : |B| ≤ field (h+1)) :
    LowerBound J B (reference J (h+1)) ∧
    (∀ X : ℕ → Config, reference J (h+1) ≤ liminf (fun n => density n (X n) J B) atTop) ∧
    (∃ μ : Measure Config, IsProbabilityMeasure μ ∧ Invariant μ ∧
      energy μ J B = reference J (h+1)) := by
  obtain ⟨_,_,u⟩ := penalizes w l r
  have b : LowerBound J B (reference J (h+1)) := fun μ _ i => (BandCost.lower u k μ i).2
  have a : LinePhase.band false J (h+1) := ⟨Nat.succ_pos _,Or.inr l,r⟩
  obtain ⟨x,t⟩ := StripeMinimum.exists_pattern a
  obtain ⟨μ,p,i,e,_⟩ := StripeMinimum.atom a t B
  exact ⟨b,arbitrary b,μ,p,i,e⟩

theorem all (l : Moments.threshold ≤ J) : ∃ h, 0 < h ∧
    ∀ B : ℝ, |B| < field h → Sharp J B h := by
  rcases le_or_gt J (s 1) with u|u
  · refine ⟨1,by decide,fun B k => ?_⟩
    have g : field 1 ≤ 23/10000 := by norm_num [field,mid]
    simpa only [index,ite_eq_left u] using
      (first_uniform l (by linarith only [u]) (k.le.trans g))
  obtain ⟨h,p,q,d⟩ := LinePhase.select (J := J) (alt := false) (Or.inl rfl)
  have e : h ≠ 1 := by
    rintro rfl
    exact u.not_ge d
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  exact ⟨j+1,Nat.succ_pos _,fun _ k => band (by omega) (q.resolve_left e) d k⟩

end Dipolar.FieldClassification
