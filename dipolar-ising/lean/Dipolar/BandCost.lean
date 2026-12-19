module

public import Dipolar.Diagonal

/-!
# Filling a stripe band by affine interpolation

The same stripe is optimal at the two ends of the band. The corner
and magnetization bounds are affine comparisons for each fixed law.
Equality in the field comparison below the threshold forces neutrality,
so the corner estimate and the axial classification apply unchanged.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open Dipolar.Stationary Dipolar.FirstBand Dipolar.CrossingCost
open Dipolar.StripeEnergy (reference)
open Dipolar.PlaneEnergy (energy)
open Dipolar.FilterMoments (defect)
open Dipolar.StripeTheorem (Sharp)

namespace Dipolar.BandCost

def Penalizes (J : ℝ) (h : ℕ) (c d : ℝ) :=
  ∀ μ : Measure Config, IsProbabilityMeasure μ → Invariant μ →
    reference J h + c * (∫ x, defect x ∂μ) ≤ energy μ J 0 ∧
    reference J h + d * |magnetization μ| ≤ energy μ J 0

variable {J B c d c' d' : ℝ} {h : ℕ} {b : ℕ → ℕ}

theorem nonnegative (μ : Measure Config) : 0 ≤ ∫ x, defect x ∂μ :=
  integral_nonneg fun _ => sq_nonneg _

theorem weaken (a : Cost h c d) (l : c' ≤ c) (r : d' ≤ d) : Cost h c' d' := by
  intro μ p inv
  obtain ⟨u,v⟩ := a μ p inv
  exact ⟨(add_le_add_right (mul_le_mul_of_nonneg_right l (nonnegative μ)) _).trans u,
    (add_le_add_right (mul_le_mul_of_nonneg_right r (abs_nonneg _)) _).trans v⟩

theorem zero (l : Lift h b) (r : Corner h b c) (u : 0 ≤ c) : Cost h c 0 := by
  intro μ p inv
  have t := corners l r inv
  exact ⟨t,by linarith only [t,mul_nonneg u (nonnegative μ)]⟩

theorem chosen (w : 1 ≤ h) : LinePhase.band false (s h) h :=
  ⟨w,Or.inr ((Moments.crossing_order false).monotone (Nat.sub_le h 1)),le_rfl⟩

theorem same (w : 1 ≤ h) : reference (s h) h = reference (s h) (h+1) := by
  have e := (LinePhase.compare (chosen w) (Nat.succ_pos h)).2.mpr
    (Or.inr (Or.inr ⟨rfl,rfl⟩))
  rw [reference,reference,StripeLaw.value,StripeLaw.value,e]

theorem interpolate (μ : Measure Config) (h : ℕ) (a b x : ℝ)
    (p : a < b) (l : a ≤ J) (r : J ≤ b)
    (i : reference a h + x ≤ energy μ a 0) (j : reference b h + x ≤ energy μ b 0) :
    reference J h + x ≤ energy μ J 0 := by
  have e : (b-J)*(energy μ a 0 - (reference a h + x)) +
      (J-a)*(energy μ b 0 - (reference b h + x)) =
      (b-a)*(energy μ J 0 - (reference J h + x)) := by
    unfold energy PlaneEnergy.bulk reference StripeEnergy.constant StripeLaw.value
      LineRigidity.widthEnergy
    simp only [div_eq_mul_inv]
    ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr p)
  rw [← e]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr i))
    (mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr j))

theorem band (w : 1 ≤ h) (l : s h ≤ J) (r : J ≤ s (h+1))
    (a : Cost h c d) (b : Cost (h+1) c d) : Penalizes J (h+1) c d := by
  intro μ p inv
  obtain ⟨i,j⟩ := a μ p inv
  rw [same w] at i j
  obtain ⟨k,t⟩ := b μ p inv
  have u : s h < s (h+1) := Moments.crossing_order false (Nat.lt_succ_self h)
  exact ⟨interpolate μ _ _ _ _ u l r i k,interpolate μ _ _ _ _ u l r j t⟩

theorem lower (q : Penalizes J h c d) (k : |B| ≤ d) (μ : Measure Config)
    [p : IsProbabilityMeasure μ] (inv : Invariant μ) :
    reference J h + (d-|B|) * |magnetization μ| ≤ energy μ J B ∧
      reference J h ≤ energy μ J B := by
  have a := le_abs_self (B*magnetization μ)
  rw [abs_mul] at a
  have t := (q μ p inv).2
  rw [energy,zero_mul,sub_zero] at t
  rw [energy]
  constructor <;> linarith only [t,a,mul_nonneg (sub_nonneg.mpr k) (abs_nonneg (magnetization μ))]

theorem classify (w : LinePhase.band false J h) (q : Penalizes J h c d)
    (a : 0 < c) (k : B = 0 ∨ |B| < d) : Sharp J B h := by
  apply StripeTheorem.of_stationary w
  intro μ p inv
  have i : reference J h ≤ energy μ J 0 :=
    (le_add_of_nonneg_right (mul_nonneg a.le (nonnegative μ))).trans (q μ p inv).1
  have t : reference J h ≤ energy μ J B ∧
      (energy μ J B = reference J h → energy μ J 0 = reference J h) := by
    rcases k with rfl|b
    · exact ⟨i,id⟩
    obtain ⟨u,v⟩ := lower q b.le μ inv
    refine ⟨v,fun eq => ?_⟩
    have z : magnetization μ = 0 :=
      abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right (by linarith only [eq,u])
        (sub_pos.mpr b)) (abs_nonneg _))
    simpa only [energy,z,mul_zero,sub_zero] using eq
  refine ⟨t.1,fun eq => ?_,fun o => StripeMinimum.sufficient inv w o _⟩
  have e := t.2 eq
  have f := (q μ p inv).1
  have g := FirstTransition.all_flat inv (le_antisymm
    (nonpos_of_mul_nonpos_right (by linarith only [e,f]) a) (nonnegative μ))
  exact (StripeMinimum.axial inv w g).2.mp e

theorem complete_band (w : 1 ≤ h) (l : s h ≤ J) (r : J ≤ s (h+1))
    (i : Cost h c d) (j : Cost (h+1) c d) (a : 0 < c) (k : B = 0 ∨ |B| < d) :
    Sharp J B (h+1) :=
  classify ⟨Nat.succ_pos h,Or.inr l,r⟩ (band w l r i j) a k

end Dipolar.BandCost
