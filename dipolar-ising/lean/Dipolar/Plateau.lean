module

public import Dipolar.FirstTransition
public import Dipolar.StrongField

/-!
# The full width-one interval in a field

Use the same width-one orbit at the accumulation point and the first
ordinary crossing. Affinity in both parameters gives a linearly varying
field bound between the two endpoints. Equality before the crossing
requires equality at the accumulation point.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open Dipolar.Stationary Dipolar.PlaneEnergy Dipolar.FirstBand
open Dipolar.Moments (threshold)
open Dipolar.EdgeInterpolation (base)
open Dipolar.StripeEnergy (reference)
open Dipolar.StripeLaw (optimal)

namespace Dipolar.Plateau

def ceiling (J : ℝ) :=
  if J ≤ s 1 then ((3/5)*(s 1-J) + (23/10000)*(J-threshold))/(s 1-threshold)
  else 23/10000

def orient (m b : ℝ) := if 0 ≤ m then b else -b

theorem norm_orient (m : ℝ) {b : ℝ} (p : 0 ≤ b) : |orient m b| = b := by
  unfold orient
  split <;> simp [abs_of_nonneg p]

theorem product (m b : ℝ) : orient m b * m = b * |m| := by
  unfold orient
  split
  · rw [abs_of_nonneg ‹_›]
  · rw [abs_of_neg (lt_of_not_ge ‹_›),neg_mul,mul_neg]

theorem start : ceiling threshold = 3/5 := by
  rw [ceiling,ite_eq_left FirstBand.above.le]
  have p := sub_pos.mpr FirstBand.above
  field_simp
  ring

theorem finish : ceiling (s 1) = 23/10000 := by
  rw [ceiling,ite_eq_left le_rfl]
  have p := sub_pos.mpr FirstBand.above
  field_simp
  ring

theorem guaranteed (J : ℝ) : 23/10000 ≤ ceiling J := by
  rw [ceiling]
  split
  · rw [le_div_iff₀ (sub_pos.mpr FirstBand.above)]
    linarith
  · exact le_rfl

theorem coincide (v : Bool) (y : Board.Phase 1) :
    Board.sample (show 0 < 1 by decide) v 0 y =
      StripeGeometry.sample (show 0 < 1 by decide) (!v) y := by
  funext a
  simp [Board.sample,Board.offset,StripeGeometry.sample]

theorem transfer {x : Config} (u : CheckerLaw.optimal threshold 0 x) (J : ℝ) :
    optimal J 1 x := by
  obtain ⟨v,b⟩ := u
  obtain ⟨_,y,rfl⟩ := ((BoardOrbit.explicit _ _ _ _).mp b).resolve_right
    (fun t => (Nat.lt_irrefl 0) t.1)
  exact ⟨1,by decide,Or.inl rfl,!v,y,coincide v y⟩

theorem matching : CheckerBound.reference threshold 0 = base := by
  let p : 0 < (1:ℕ) := by decide
  let _ := CheckerMinimum.probability p false 0
  have a : ∀ᵐ x ∂CheckerMinimum.orbitLaw p false 0, optimal threshold 1 x := by
    filter_upwards [CheckerMinimum.support p false 0] with x h
    obtain ⟨y,rfl⟩ := h
    exact ⟨1,p,Or.inl rfl,true,y,coincide false y⟩
  have e := StripeMinimum.sufficient (CheckerMinimum.stationary p false 0)
    (lower_band FirstBand.above.le) a 0
  rw [CheckerMinimum.limiting le_rfl,one] at e
  exact e

variable {μ : Measure Config} [IsProbabilityMeasure μ] {J B : ℝ}

theorem left (inv : Invariant μ) :
    let b := orient (magnetization μ) (3/5)
    base ≤ energy μ threshold b ∧
      (energy μ threshold b = base → ∀ᵐ x ∂μ, CheckerLaw.optimal threshold 0 x) := by
  intro b
  have p : |b| ≤ 3/5 := (norm_orient _ (by norm_num)).le
  have h := StrongField.classification inv (h := 0) (Or.inl ⟨rfl,le_rfl⟩)
    (lt_trans (by norm_num) (StrongField.uniform le_rfl p 0))
  rw [matching] at h
  exact ⟨h.1,h.2.mp⟩

theorem right (inv : Invariant μ) :
    base ≤ energy μ (s 1) (orient (magnetization μ) (23/10000)) := by
  have b : FirstTransition.allowed (orient (magnetization μ) (23/10000)) :=
    (norm_orient _ (by norm_num)).le
  have a : FirstTransition.range (s 1) := by norm_num [FirstTransition.range]
  simpa only [index,ite_eq_left le_rfl,one] using FirstTransition.lower inv a b

theorem interpolation (μ : Measure Config) (l : J ≤ s 1) (b : |B| ≤ ceiling J) :
    (s 1-J) * (energy μ threshold (orient (magnetization μ) (3/5)) - base) +
    (J-threshold) * (energy μ (s 1) (orient (magnetization μ) (23/10000)) - base) ≤
    (s 1-threshold) * (energy μ J B - base) := by
  rw [ceiling,ite_eq_left l,le_div_iff₀ (sub_pos.mpr FirstBand.above)] at b
  have e := le_abs_self (B*magnetization μ)
  rw [abs_mul] at e
  unfold energy bulk
  rw [product,product]
  linarith only [mul_le_mul_of_nonneg_right b (abs_nonneg (magnetization μ)),
    mul_le_mul_of_nonneg_left e (sub_pos.mpr FirstBand.above).le]

theorem full (inv : Invariant μ) (a : threshold ≤ J) (z : J ≤ s 1 + 34/100)
    (b : |B| ≤ ceiling J) :
    reference J (index J) ≤ energy μ J B ∧
      (energy μ J B = reference J (index J) ↔ ∀ᵐ x ∂μ, optimal J (index J) x) := by
  rcases lt_or_ge J (s 1) with u|u
  · have w := lower_band u.le
    rw [index,ite_eq_left u.le]
    refine ⟨?_,?_,fun r => StripeMinimum.sufficient inv w r B⟩
    · rw [one,← sub_nonneg,← mul_nonneg_iff_of_pos_left (sub_pos.mpr FirstBand.above)]
      exact (add_nonneg (mul_nonneg (sub_nonneg.mpr u.le) (sub_nonneg.mpr (left inv).1))
        (mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr (right inv)))).trans
          (interpolation μ u.le b)
    · rw [one]
      intro e
      have h := interpolation μ u.le b
      rw [e,sub_self,mul_zero] at h
      have k := mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr (right inv))
      have d := (left inv).2 (le_antisymm (le_of_sub_nonpos
        (nonpos_of_mul_nonpos_right (by linarith only [h,k]) (sub_pos.mpr u))) (left inv).1)
      exact d.mono fun _ hx => transfer hx J
  · have p : FirstTransition.allowed B := by
      rcases u.eq_or_lt with e|e
      · rw [← e,finish] at b;exact b
      · rw [ceiling,ite_eq_right (not_le.mpr e)] at b;exact b
    have r : FirstTransition.range J := abs_le.mpr ⟨by linarith,by linarith⟩
    exact ⟨FirstTransition.lower inv r p,FirstTransition.classification inv r p⟩

end Dipolar.Plateau
