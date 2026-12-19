module

public import Dipolar.ThermalSeries
public import Thermal.EnergyLaw

/-!
# Latent heat for the two states on the coexistence curve
-/

@[expose] public section
noncomputable section
open Filter Topology Real Set
open Dipolar.GibbsStability Dipolar.LabelSlope Dipolar.SpinCutoff
open Dipolar.UniformDeletion Dipolar.Coexistence
open Thermal Thermal.ExpClose Thermal.TwinSlopes
open Thermal.Crossing (separation separation_bounds)
open scoped Classical
open Dipolar.ThermalSeries
open Thermal.StripeSignal (stripe value signal_mean)
namespace Dipolar.PhaseEnergy

variable {h : ℕ} {t : Bool} {β γ A B Y a b : ℝ}
variable {J F G : ℝ → ℝ} {f : Pattern h t → Laws} {q₀ q₁ : Labels h t}

def reading (f : Pattern h t → Laws) :=
  CoexistenceHeat.gap h (f (lower h t)) (f (upper h t))

def heat (J : ℝ → ℝ) (f : Pattern h t → Laws) (β : ℝ) :=
  HeatJump.density (J β⁻¹) (f (upper h t) β) (2*(h+1)) -
  HeatJump.density (J β⁻¹) (f (lower h t) β) (2*h)

def relative (f : Pattern h t → Laws) (β : ℝ) := reading f β / separation h

variable (k : Curve h t a b J f)
include k

theorem exchange (p : 0 < h) :
    Close (relative f) (fun _ => 1) := by
  have n := (separation_bounds p).1
  refine ⟨a,16/separation h,k.decay,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop b] with β x
  have o := k.positive.trans x
  have r := k.atTemperature β⁻¹ ⟨inv_pos.mpr o,(inv_lt_inv₀ o k.positive).mpr x⟩
  simp only [inv_inv] at r
  obtain ⟨_,_,⟨_,s⟩,_⟩ := r
  have i : |second h (f (lower h t)) β - value h t| ≤ 8*exp (-(a*β)) := by
    rw [← signal_mean p t]
    exact EnergyProfile.pinned_response (s (lower h t)).1.pin (Nat.mul_pos (by decide) p)
  have j : |second (h+1) (f (upper h t)) β - value (h+1) t| ≤ 8*exp (-(a*β)) := by
    rw [← signal_mean (Nat.succ_pos h) t]
    exact EnergyProfile.pinned_response (s (upper h t)).1.pin
      (Nat.mul_pos (by decide) (Nat.succ_pos h))
  have q : value (h+1) t - value h t = separation h := StripeSignal.gap p t
  rw [relative, div_sub_one n.ne', abs_div, abs_of_pos n, div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right n, reading, CoexistenceHeat.gap, mul_comm β a, abs_le]
  constructor <;> linarith only [q,(abs_le.mp i),(abs_le.mp j)]

theorem identity (p : 0 < h) (x : b < β) :
    heat J f β = (deriv (z h t J) β - z h t J β * β⁻¹) * relative f β ∧
    heat J f β = -β⁻¹ * deriv J β⁻¹ * reading f β ∧
    0 < reading f β ∧ |heat J f β| ≤ HeatJump.jump (J β⁻¹) β := by
  have o := k.positive.trans x
  have r := k.atTemperature β⁻¹ ⟨inv_pos.mpr o,(inv_lt_inv₀ o k.positive).mpr x⟩
  simp only [inv_inv] at r
  obtain ⟨_,_,_,_,_,_,_,w,e,s⟩ := r
  have n := (separation_bounds p).1
  have d : heat J f β = -β⁻¹ * deriv J β⁻¹ * reading f β := e
  refine ⟨?_,d,(half_pos n).trans_le w,s⟩
  rw [d,(ThermalSeries.derivative k x).deriv, z, relative]
  field_simp
  ring

variable {d : ℝ}

theorem asymptotic (p : 0 < h)
    (l : Close (wave B (z h t J)) (fun _ => d))
    (s : Close (wave B (deriv (z h t J))) (fun _ => -B*d)) :
    Close (wave B (heat J f)) (fun β => -(B + β⁻¹)*d) := by
  exact EnergyLaw.asymptotic (exchange k p)
    ((eventually_gt_atTop b).mono (fun _ x => (identity k p x).1)) l s

theorem signed (p : 0 < h) (n : 0 < B) (e : d ≠ 0)
    (y : Close (wave B (heat J f)) (fun β => -(B + β⁻¹)*d)) :
    ∀ᶠ β in atTop, d*heat J f β < 0 ∧ 0 < d*deriv J β⁻¹ ∧
      0 < HeatJump.jump (J β⁻¹) β ∧
      ¬ DifferentiableAt ℝ (fun x => Periodic.pressure 3 x (J β⁻¹)) β := by
  exact EnergyLaw.signed (p := 3) (U := reading f)
    ((eventually_gt_atTop b).mono (fun _ x => (identity k p x).2)) n e y

end Dipolar.PhaseEnergy
