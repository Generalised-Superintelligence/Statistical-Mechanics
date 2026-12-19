module

public import Dipolar.FieldClassification
public import Dipolar.FieldTail

/-!
# Stability and the critical field

The critical field is defined by the stationary energy infimum itself.
The lower endpoint is included for equality of the infima. Below the
endpoint one also has equality of the sets of minimizing laws.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set Dipolar.Stationary Dipolar.BoundaryError
open Dipolar.FirstBand Dipolar.StripeTheorem
open Dipolar.PlaneEnergy (energy)
open Dipolar.StripeEnergy (reference)
open Dipolar.Diagonal (field)
open scoped Asymptotics

namespace Dipolar.CriticalField

def energies (J B : ℝ) := {E : ℝ | ∃ μ : Measure Config, IsProbabilityMeasure μ ∧ Invariant μ ∧
    energy μ J B = E}

def minimum (J B : ℝ) := sInf (energies J B)
def plateau (J : ℝ) := {B : ℝ | 0 ≤ B ∧ minimum J B = minimum J 0}
def critical (J : ℝ) := sSup (plateau J)

def Stable (J B : ℝ) : Prop :=
  minimum J B = minimum J 0 ∧
  ∀ μ : Measure Config, IsProbabilityMeasure μ → Invariant μ →
    (energy μ J B = minimum J B ↔ energy μ J 0 = minimum J 0)

variable {J B E : ℝ} {h : ℕ}

theorem attained (l : LowerBound J B E) (a : E ∈ energies J B) : minimum J B = E := by
  refine IsLeast.csInf_eq ⟨a,?_⟩
  rintro _ ⟨μ,p,i,rfl⟩
  exact l μ p i

theorem checker (l : J ≤ Moments.threshold) (k : |B| ≤ 3/5) : Stable J B := by
  obtain ⟨h,w⟩ := LineGain.exists_choice J
  have f (b : ℝ) (r : |b| ≤ 3/5) : minimum J b = CheckerBound.reference J h ∧
      ∀ μ : Measure Config, IsProbabilityMeasure μ → Invariant μ →
        (energy μ J b = CheckerBound.reference J h ↔ ∀ᵐ x ∂μ, CheckerLaw.optimal J h x) := by
    have a := (StrongField.sharp w (lt_trans (by norm_num) (StrongField.uniform l r h))).2.2.2
    exact ⟨attained (fun μ p i => (a μ p i).1) (CheckerMinimum.attained w b),
      fun μ p i => (a μ p i).2⟩
  obtain ⟨e,u⟩ := f B k
  obtain ⟨d,v⟩ := f 0 (by norm_num)
  unfold Stable
  rw [e,d]
  exact ⟨rfl,fun μ p i => (u μ p i).trans (v μ p i).symm⟩

theorem stripe_inf (t : Sharp J B h) : minimum J B = reference J h := by
  obtain ⟨w,_,⟨x,a⟩,_,s⟩ := t
  obtain ⟨μ,p,i,e,_⟩ := StripeMinimum.atom w a B
  exact attained (fun ν b v => (s ν b v).1) ⟨μ,p,i,e⟩

theorem stripes (b : Sharp J B h) (z : Sharp J 0 h) : Stable J B := by
  unfold Stable
  rw [stripe_inf b,stripe_inf z]
  exact ⟨rfl,fun μ p i => (b.2.2.2.2 μ p i).2.trans (z.2.2.2.2 μ p i).2.symm⟩

theorem first (l : Moments.threshold ≤ J) (r : J ≤ s 1 + 34/100)
    (b : |B| ≤ Plateau.ceiling J) : Stable J B :=
  stripes (first_crossing l r b) (first_uniform l r (by norm_num))

theorem second (l : s 1 ≤ J) (r : J ≤ s 2)
    (b : |B| < SecondTransition.ceiling J) : Stable J B :=
  stripes (SecondTransition.band l r b) (SecondTransition.uniform l r (by norm_num))

theorem regular (w : 1 ≤ h) (l : s h ≤ J) (r : J ≤ s (h+1))
    (k : |B| < field (h+1)) : Stable J B :=
  stripes (FieldClassification.band w l r k) (FieldClassification.band w l r
    (by rw [abs_zero];exact Diagonal.positive (Nat.succ_pos _)))

theorem closed (w : 1 ≤ h) (l : s h ≤ J) (r : J ≤ s (h+1))
    (k : |B| ≤ field (h+1)) : minimum J B = reference J (h+1) := by
  obtain ⟨q,_,a⟩ := FieldClassification.closed w l r k
  exact attained q a

theorem below (b : LinePhase.band false J h) (w : 2 ≤ h) (B : ℝ) :
    minimum J B ≤ reference J h + (TrialEnergy.ceiling h - B)/h := by
  have i : reference J h + (TrialEnergy.ceiling h - B)/h ∈ energies J B :=
    ⟨_,RunPerturbation.probability b.1,RunPerturbation.invariant b.1,TrialEnergy.trial w b B⟩
  have low : BddBelow (energies J B) := by
    refine ⟨reference J h - |B|,?_⟩
    rintro _ ⟨μ,p,t,rfl⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero b.1.ne'
    have z := FieldClassification.band (by omega : 1 ≤ n)
      (b.2.1.resolve_left (by omega)) b.2.2
      (by rw [abs_zero];exact Diagonal.positive (Nat.succ_pos n))
    have a := (z.2.2.2.2 μ p t).1
    have c : B * magnetization μ ≤ |B| :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (by
          rw [magnetization,← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans ?_
          simp_rw [spin_norm]
          simp))
    unfold energy at *
    linarith only [c,a]
  exact csInf_le low i

theorem bounds (w : 2 ≤ h) (l : s (h-1) ≤ J) (r : J ≤ s h) :
    field h ≤ critical J ∧ critical J ≤ TrialEnergy.ceiling h := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  have v : 1 ≤ n := by omega
  have k := Diagonal.positive (Nat.succ_pos n)
  have z := closed v l r (by rw [abs_zero];exact k.le)
  have a : field (n+1) ∈ plateau J :=
    ⟨k.le,(closed v l r (by rw [abs_of_pos k])).trans z.symm⟩
  have u : TrialEnergy.ceiling (n+1) ∈ upperBounds (plateau J) := by
    intro b m
    have g := below ⟨Nat.succ_pos n,Or.inr l,r⟩ w b
    rw [m.2,z] at g
    have d : 0 ≤ (TrialEnergy.ceiling (n+1)-b)/((n+1:ℕ):ℝ) := by linarith only [g]
    rw [le_div_iff₀ (by positivity : 0 < ((n+1:ℕ):ℝ)),zero_mul] at d
    exact sub_nonneg.mp d
  exact ⟨le_csSup ⟨_,u⟩ a,csSup_le ⟨_,a⟩ u⟩

theorem theorem_two :
    (∀ J B : ℝ, J ≤ Moments.threshold → |B| ≤ 3/5 → Stable J B) ∧
    (∀ J B : ℝ, Moments.threshold ≤ J → J ≤ s 1 + 34/100 →
      |B| ≤ Plateau.ceiling J → Stable J B) ∧
    (∀ J B : ℝ, s 1 ≤ J → J ≤ s 2 → |B| < SecondTransition.ceiling J → Stable J B) ∧
    (∀ h : ℕ, 2 ≤ h → ∀ J : ℝ, s (h-1) ≤ J → J ≤ s h →
      field h ≤ critical J ∧ critical J ≤ TrialEnergy.ceiling h ∧
      ∀ B : ℝ, |B| < field h → Stable J B) ∧
    (fun h : ℕ => TrialEnergy.ceiling h - π^2/(2*(h:ℝ)^2)) =O[atTop]
      (fun h : ℕ => exp (-(2*π)*h)) := by
  refine ⟨fun _ _ => checker,fun _ _ => first,fun _ _ => second,?_,FieldTail.asymptotic⟩
  intro h w J l r
  obtain ⟨a,b⟩ := bounds w l r
  refine ⟨a,b,?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  exact fun _ k => regular (by omega : 1 ≤ n) l r k

end Dipolar.CriticalField
