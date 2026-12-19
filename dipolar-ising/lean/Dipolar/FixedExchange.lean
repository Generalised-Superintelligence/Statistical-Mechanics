module

public import Dipolar.WiderCrossing
public import Thermal.PhaseFraction

/-!
# Equilibrium at the unshifted exchange

A comparison with the displaced coexistence curve identifies
which of the two periodic orbits is visible in a finite window.
The constants are uniform in the position and the equilibrium law.
-/

@[expose] public section
noncomputable section
open Real Filter Topology Dipolar.GibbsStability Dipolar.LabelSlope
open Dipolar.BlockCount Dipolar.Coexistence Dipolar.GibbsEnergy
open Thermal Thermal.SquareSignal Thermal.StripeSignal Thermal.Pure
open Thermal.StationaryResponse
open scoped Classical
open Thermal.PeriodicDefects Thermal.Patterns
open Thermal.Crossing (separation)
namespace Dipolar.FixedExchange

def selected (h : ℕ) (t : Bool) (w : ℕ) :=
  ∀ S : Finset Plane, ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ β : ℝ in atTop,
    ∀ μ, At β (exchange t h) μ → ∀ i, chance μ (orbit w t) S i ≤ C * exp (-(β*r))

variable {h w : ℕ} {t : Bool} {a B κ β : ℝ} {J : ℝ → ℝ} {f : Pattern h t → TwinSlopes.Laws}

theorem combine (p : 0 < h) (b : 0 < β) {x : ℝ}
    (e : separation h * x ≤ 8*exp (-(a*β)) + 5*exp (1-β*κ)) :
    x ≤ (8+5*exp 1)/separation h * exp (-(β*min a κ)) := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (TwoSignals.positive p),mul_comm x]
  have l : exp (-(a*β)) ≤ exp (-(β*min a κ)) := by
    rw [exp_le_exp,neg_le_neg_iff,mul_comm a]
    exact mul_le_mul_of_nonneg_left (min_le_left ..) b.le
  have u : exp (1-β*κ) ≤ exp 1 * exp (-(β*min a κ)) := by
    rw [← exp_add,exp_le_exp,sub_eq_add_neg]
    exact add_le_add_right (neg_le_neg (mul_le_mul_of_nonneg_left (min_le_right ..) b.le)) _
  linarith only [e,l,u]

theorem narrow (p : 0 < h) (v : Coexistence.Curve h t a B J f)
    (s : ∀ᶠ β : ℝ in atTop, exchange t h < J β⁻¹) : selected h t h := by
  intro S
  obtain ⟨κ,k,c⟩ := TwoSignals.price (crossing_cost p t) S
  refine ⟨min a κ,(8+5*exp 1)/separation h,lt_min v.decay k,
    div_pos (by positivity) (TwoSignals.positive p),?_⟩
  filter_upwards [s,eventually_gt_atTop B] with β e l
  have b := v.positive.trans l
  have r := v.atTemperature β⁻¹ ⟨inv_pos.mpr b,(inv_lt_inv₀ b v.positive).mpr l⟩
  simp only [inv_inv] at r
  obtain ⟨_,g⟩ := r.2.2.1
  have u := (g (Coexistence.lower h t)).1
  exact fun μ z i => combine p b (PhaseFraction.low p c b z e u.pure.1 u.pin i)

theorem wide (p : 0 < h) (v : Coexistence.Curve h t a B J f)
    (s : ∀ᶠ β : ℝ in atTop, J β⁻¹ < exchange t h) : selected h t (h+1) := by
  intro S
  obtain ⟨κ,k,c⟩ := TwoSignals.price (crossing_cost p t) S
  refine ⟨min a κ,(8+5*exp 1)/separation h,lt_min v.decay k,
    div_pos (by positivity) (TwoSignals.positive p),?_⟩
  filter_upwards [s,eventually_gt_atTop B] with β e l
  have b := v.positive.trans l
  have r := v.atTemperature β⁻¹ ⟨inv_pos.mpr b,(inv_lt_inv₀ b v.positive).mpr l⟩
  simp only [inv_inv] at r
  obtain ⟨_,g⟩ := r.2.2.1
  have u := (g (Coexistence.upper h t)).1
  exact fun μ z i => combine p b (PhaseFraction.high p c b z e u.pure.1 u.pin i)

theorem staggered (b : 2 ≤ h) :
    ∃ a B J f, Coexistence.Curve h true a B J f ∧ WiderCrossing.location h J ∧
      (∀ᶠ β : ℝ in atTop, J β⁻¹ < exchange true h) ∧ selected h true (h+1) := by
  obtain ⟨a,B,J,f,v,l,z⟩ := WiderCrossing.transition b
  exact ⟨a,B,J,f,v,l,z,wide (by omega) v z⟩

theorem first : selected 1 true 1 := by
  obtain ⟨a,B,J,f,v,l,_⟩ := FirstExcitation.selection
  exact narrow (by decide) v (CheckerSelection.above l)

end Dipolar.FixedExchange
