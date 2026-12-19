module

public import Dipolar.SecondSquare

/-!
# The entire width-two band and the tie with width three

The lower bound and the stationary equality case are for the physical
inverse-cube interaction. We retain the stronger field and corner
penalties at their respective endpoints and interpolate them.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real
open Dipolar.FirstBand Dipolar.SecondSquare Dipolar.SecondPolynomial
open Dipolar.CrossingCost Dipolar.Diagonal Dipolar.StripeBands
open Dipolar.Stationary Dipolar.StripeTheorem Dipolar.BandCost
open Dipolar.FilterMoments (defect)
open Dipolar.StripeEnergy (reference)
open Dipolar.StripeLaw (optimal)
open Dipolar.PlaneEnergy (energy)

namespace Dipolar.SecondTransition

variable {J B : ℝ}

theorem corner : Corner 2 (TriangleLift.split 2) (1/2000) := by
  intro x y
  rw [show 4*(1/2000:ℝ) = 2/1000 by norm_num]
  exact (full x y).1

theorem stable : Stable 2 (TriangleLift.split 2) (slope 2) := by
  intro k x y e
  rw [node,node]
  have t : 0 ≤ N (X x)*N (X y) := by
    rw [← node,← node]
    exact mul_nonneg (HermiteEdge.nonnegative _ _) (HermiteEdge.nonnegative _ _)
  have u : ‖EvenSignal.amplitude step 2 k‖^2 ≤ 4 := by
    have h := Diagonal.length 2 k
    norm_num at h
    nlinarith [norm_nonneg (EvenSignal.amplitude step 2 k)]
  apply le_trans _ (full x y).2
  norm_num [Diagonal.slope,mid]
  linarith only [mul_le_mul_of_nonneg_left u t]

theorem tests : FieldTest 2 := ⟨_,SecondData.admissible,corner,stable⟩

theorem scale : field 2 = 1/6250 := by norm_num [field,mid]

theorem cost : Cost 2 (1/2000) (1/6250) := by
  rw [← scale]
  exact certificate SecondData.admissible corner stable

def interpolate (J a b : ℝ) :=
  ((s 2-J)*a+(J-s 1)*b)/(s 2-s 1)
def ceiling (J : ℝ) := interpolate J (23/10000) (1/6250)
def penalty (J : ℝ) := interpolate J (1/16000) (1/2000)

theorem start (a b : ℝ) : interpolate (s 1) a b = a := by
  have p := sub_pos.mpr (Moments.crossing_order false (show 1 < 2 by decide))
  change 0 < s 2 - s 1 at p
  rw [interpolate,sub_self,zero_mul,add_zero,mul_div_cancel_left₀ _ p.ne']

theorem finish (a b : ℝ) : interpolate (s 2) a b = b := by
  have p := sub_pos.mpr (Moments.crossing_order false (show 1 < 2 by decide))
  change 0 < s 2 - s 1 at p
  rw [interpolate,sub_self,zero_mul,zero_add,mul_div_cancel_left₀ _ p.ne']

theorem floor {a b v : ℝ} (l : s 1 ≤ J) (r : J ≤ s 2) (i : v ≤ a) (j : v ≤ b) :
    v ≤ interpolate J a b := by
  rw [interpolate,le_div_iff₀ (by linarith only [FirstBand.gap])]
  linarith only [mul_le_mul_of_nonneg_left i (sub_nonneg.mpr r),
    mul_le_mul_of_nonneg_left j (sub_nonneg.mpr l)]

theorem line (μ : Measure Config) (a b x : ℝ) (l : s 1 ≤ J) (r : J ≤ s 2)
    (i : reference (s 1) 1 + a*x ≤ energy μ (s 1) 0)
    (j : reference (s 2) 2 + b*x ≤ energy μ (s 2) 0) :
    reference J 2 + interpolate J a b * x ≤ energy μ J 0 := by
  rw [FirstBand.one] at i
  rw [FirstBand.two] at j ⊢
  rw [interpolate,div_mul_eq_mul_div,← le_sub_iff_add_le',div_le_iff₀
    (by linarith only [FirstBand.gap])]
  unfold energy PlaneEnergy.bulk at *
  linarith only [mul_le_mul_of_nonneg_left i (sub_nonneg.mpr r),
    mul_le_mul_of_nonneg_left j (sub_nonneg.mpr l)]

theorem penalized (l : s 1 ≤ J) (r : J ≤ s 2) : Penalizes J 2 (penalty J) (ceiling J) := by
  intro μ p inv
  obtain ⟨i,j⟩ := CrossingCost.first μ p inv
  obtain ⟨u,v⟩ := cost μ p inv
  exact ⟨line μ _ _ _ l r i u,line μ _ _ _ l r j v⟩

theorem band (l : s 1 ≤ J) (r : J ≤ s 2) (b : |B| < ceiling J) : Sharp J B 2 :=
  classify ⟨by decide,Or.inr l,r⟩ (penalized l r)
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/16000)
      (floor l r le_rfl (by norm_num))) (Or.inr b)

theorem uniform (l : s 1 ≤ J) (r : J ≤ s 2) (b : |B| < 1/6250) : Sharp J B 2 :=
  band l r (b.trans_le (floor l r (by norm_num) le_rfl))

theorem explicit {x : Config} :
    optimal J 2 x ↔ (J = s 1 ∧ width 1 x) ∨ width 2 x ∨ (J = s 2 ∧ width 3 x) := by
  constructor
  · rintro ⟨k,p,t,v,y,rfl⟩
    rcases t with rfl|⟨e,t⟩|⟨rfl,t⟩
    · exact Or.inr (Or.inl ⟨p,v,y,rfl⟩)
    · have : k = 1 := by omega
      subst k
      exact Or.inl ⟨t,p,v,y,rfl⟩
    · exact Or.inr (Or.inr ⟨t,p,v,y,rfl⟩)
  · rintro (⟨t,p,v,y,rfl⟩|⟨p,v,y,rfl⟩|⟨t,p,v,y,rfl⟩)
    · exact ⟨1,p,Or.inr (Or.inl ⟨rfl,t⟩),v,y,rfl⟩
    · exact ⟨2,p,Or.inl rfl,v,y,rfl⟩
    · exact ⟨3,p,Or.inr (Or.inr ⟨rfl,t⟩),v,y,rfl⟩

theorem at_crossing (b : |B| < 1/6250) :
    ∀ μ : Measure Config, IsProbabilityMeasure μ → Invariant μ →
      reference (s 2) 2 ≤ energy μ (s 2) B ∧
      (energy μ (s 2) B = reference (s 2) 2 ↔ ∀ᵐ x ∂μ, width 2 x ∨ width 3 x) := by
  have l : s 1 < s 2 := Moments.crossing_order false (by decide)
  intro μ p inv
  have u := (uniform l.le le_rfl b).2.2.2.2 μ p inv
  simpa only [explicit,l.ne',false_and,false_or,le_rfl,true_and] using u

theorem through (l : Moments.threshold ≤ J) (r : J ≤ s 2) (b : |B| < 1/6250) :
    ∃ h, Sharp J B h := by
  rcases le_total J (s 1) with i|i
  · exact ⟨_,first_uniform l (by linarith) (by linarith)⟩
  · exact ⟨2,uniform i r b⟩

end Dipolar.SecondTransition
