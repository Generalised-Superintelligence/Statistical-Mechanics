module

public import Dipolar.FiniteCorners

/-!
# Classification through the ninth ordinary crossing

The field at an endpoint can be taken from that endpoint alone.
Inside each band the smaller of the two endpoint fields suffices.
The statement Sharp includes the open-square energy bound for
arbitrary configurations and the full stationary equality case.
-/

@[expose] public section
noncomputable section
open MeasureTheory Dipolar.StripeBands Dipolar.FiniteCorners Dipolar.Stationary
open Dipolar.Diagonal Dipolar.FirstBand Dipolar.StripeTheorem Dipolar.StripeLaw
open Dipolar.StripeEnergy (reference)
open Dipolar.PlaneEnergy (energy)

namespace Dipolar.FiniteBands

def Through (n : ℕ) : Prop := ∀ i, 2 ≤ i → i ≤ n → FieldTest i

variable {n h : ℕ} {J B : ℝ}

theorem nine : Through 9 := by
  intro i p q
  interval_cases i
  · exact SecondTransition.tests
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9

theorem weaker (w : 1 ≤ h) (t : h ≤ n) : field n ≤ field h := by
  induction n, t using Nat.le_induction with
  | base => exact le_rfl
  | succ k u ih => exact (decreasing (by omega)).trans ih

theorem endpoint (a : Through n) (w : 1 ≤ h) (t : h ≤ n) (b : |B| < field h) :
    Sharp (s h) B h :=
  BandCost.classify (BandCost.chosen w) (field_cost w (fun z => a h z t))
    (by unfold strength;split <;> norm_num) (Or.inr b)

theorem band (a : Through n) (w : 1 ≤ h) (t : h+1 ≤ n) (l : s h ≤ J) (r : J ≤ s (h+1))
    (b : |B| < field (h+1)) : Sharp J B (h+1) :=
  in_field w l r (fun i => a h i (by omega)) (a _ (by omega) t) b

theorem through (a : Through n) (w : 1 ≤ n) (l : Moments.threshold ≤ J)
    (r : J ≤ s n) (b : |B| < field n) : ∃ h, Sharp J B h := by
  rcases le_or_gt J (s 1) with u|u
  · have g : field 1 ≤ 23/10000 := by norm_num [field,mid]
    exact ⟨_,first_uniform l (by linarith) ((b.le.trans (weaker le_rfl w)).trans g)⟩
  rcases r.eq_or_lt with e|e
  · subst J
    exact ⟨n,endpoint a w le_rfl b⟩
  obtain ⟨h,p,q,d⟩ := LinePhase.select (J := J) (alt := false) (Or.inl rfl)
  have g : 1 < h := by
    by_contra! z
    exact u.not_ge (d.trans ((Moments.crossing_order false).monotone z))
  have t : h ≤ n := by
    by_contra! z
    exact e.not_ge (((Moments.crossing_order false).monotone (by omega : n ≤ h-1)).trans
      (q.resolve_left (by omega)))
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  exact ⟨h+1,band a (by omega) t (q.resolve_left (by omega)) d
    (b.trans_le (weaker p t))⟩

theorem crossing_pattern {x : Config} :
    optimal (s h) h x ↔ width h x ∨ width (h+1) x := by
  constructor
  · rintro ⟨k,p,u,v,y,rfl⟩
    rcases u with rfl|⟨e,t⟩|⟨rfl,_⟩
    · exact Or.inl ⟨p,v,y,rfl⟩
    · exact False.elim ((Moments.crossing_order false (by omega : k < h)).ne t.symm)
    · exact Or.inr ⟨p,v,y,rfl⟩
  · rintro (⟨p,v,y,rfl⟩|⟨p,v,y,rfl⟩)
    · exact ⟨h,p,Or.inl rfl,v,y,rfl⟩
    · exact ⟨h+1,p,Or.inr (Or.inr ⟨rfl,rfl⟩),v,y,rfl⟩

theorem ties (w : 1 ≤ h) (t : h ≤ 9) (b : |B| < field h) :
    ∀ μ : Measure Config, IsProbabilityMeasure μ → Invariant μ →
      reference (s h) h ≤ energy μ (s h) B ∧
      (energy μ (s h) B = reference (s h) h ↔ ∀ᵐ x ∂μ, width h x ∨ width (h+1) x) := by
  intro μ p inv
  simpa only [crossing_pattern] using (endpoint nine w t b).2.2.2.2 μ p inv

theorem ninth (l : Moments.threshold ≤ J) (r : J ≤ s 9) (b : |B| < 9/685900) :
    ∃ h, Sharp J B h :=
  through nine (by decide) l r (by norm_num [field,mid];exact b)

end Dipolar.FiniteBands
