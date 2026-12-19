module

public import Dipolar.ClosedReference
public import Dipolar.LateBands
public import Dipolar.StrongField

/-!
# Ground states of the inverse-cube square-lattice model at zero field

The energy inequality is for arbitrary sequences of square samples.
The characterization of equality is for translation-invariant laws.
Every exchange is included, with both widths allowed at a crossing.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open Dipolar.Stationary Dipolar.FirstBand Dipolar.OpenHamiltonian
open Dipolar.StripeTheorem Dipolar.Moments
open Dipolar.PlaneKernel (Site)
open Dipolar.PlaneEnergy (energy)

namespace Dipolar.ZeroField

def Classifies (J E : ℝ) (patterns : Config → Prop) : Prop :=
  (∀ X : ℕ → Config, E ≤ liminf (fun n => density n (X n) J 0) atTop) ∧
  (∃ x, patterns x) ∧
  (∀ x, patterns x → ∀ a : ℕ → Site,
    Tendsto (fun n => density n (shift (a n) x) J 0) atTop (𝓝 E)) ∧
  (∀ μ : Measure Config, IsProbabilityMeasure μ → Invariant μ →
    E ≤ energy μ J 0 ∧ (energy μ J 0 = E ↔ ∀ᵐ x ∂μ, patterns x))

variable {h : ℕ} {J : ℝ}

theorem corners (t : 3 ≤ h) : CornerReduction.Test h := by
  rcases le_or_gt h 31 with e|e
  · exact LateBands.finite t e
  · exact NodeWindow.reduce (by omega) (ClosedReference.wide h e)

theorem crossing (p : 1 ≤ h) : Sharp (s h) 0 h := by
  obtain ⟨_,w,k⟩ := CornerReduction.cost p corners
  exact BandCost.classify (BandCost.chosen p) k w (Or.inl rfl)

theorem stripes (l : threshold ≤ J) : ∃ h, Sharp J 0 h :=
  LateBands.unbounded ClosedReference.wide l

theorem selected (l : threshold ≤ J) (t : LinePhase.band false J h) : Sharp J 0 h := by
  obtain ⟨p,w,r⟩ := t
  by_cases e : h = 1
  · subst h
    change J ≤ s 1 at r
    simpa only [index,ite_eq_left r] using
      (first_uniform l (by linarith only [r]) (by norm_num : |(0:ℝ)| ≤ 23/10000))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  exact CornerReduction.band (by omega) (w.resolve_left e) r corners corners

theorem ground_states (J : ℝ) :
    (J ≤ threshold → ∃ h, LineGain.choice J h ∧
      Classifies J (CheckerBound.reference J h) (CheckerLaw.optimal J h)) ∧
    (threshold ≤ J → ∃ h, LinePhase.band false J h ∧
      Classifies J (StripeEnergy.reference J h) (StripeLaw.optimal J h)) := by
  exact ⟨fun l => StrongField.checkerboards l (by norm_num),fun l => stripes l⟩

end Dipolar.ZeroField
