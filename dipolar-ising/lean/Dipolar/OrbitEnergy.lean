module

public import Dipolar.OrbitReadings
public import Thermal.EnergyLaw

/-!
# Energy difference and the slope of a coexistence line
-/

@[expose] public section
noncomputable section
open Filter Topology Real Set
open Dipolar.ThermalInput Dipolar.ThermalArc Dipolar.StripeLimit Dipolar.UniformDeletion
open Dipolar.OrbitSlopes Dipolar.TwoOrbits
open Thermal Thermal.SquareSignal Thermal.Periodic Thermal.TwinSlopes
open scoped Classical
open Dipolar.OrbitUniqueness Dipolar.OrbitExpansion
open Thermal.EnergyProfile Thermal.PairReading Thermal.Clapeyron Thermal.ExpClose
open Dipolar.OrbitReadings
namespace Dipolar.OrbitEnergy

variable {O : OrbitPair} {a b x y B : ℝ} {J : ℝ → ℝ} {f : O.Label → Laws}
variable {d : ℝ}

def heat (c : O.Setup) (J : ℝ → ℝ) (f : O.Label → Laws) (x : ℝ) :=
  PowerJump.density O.R.dim (J x⁻¹) (f (high c) x) (c.n+1) -
  PowerJump.density O.R.dim (J x⁻¹) (f (low c) x) (c.n+1)

def relative (c : O.Setup) (f : O.Label → Laws) (x : ℝ) := difference c f x / O.gap

variable (k : TwoOrbits.Curve O a b J f) (c : O.Setup)
include k

theorem exchange : Close (relative c f) (fun _ => 1) := by
  have n := c.data.sep
  refine ⟨a,16/O.gap,k.decay,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop b] with x h
  have q : baseSignal c (high c) - baseSignal c (low c) = O.gap := OrbitSignal.separation c
  rw [relative,div_sub_one n.ne',abs_div,abs_of_pos n,div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right n,difference,mul_comm x a,abs_le]
  constructor <;> linarith only [q,(abs_le.mp (OrbitReadings.signal k c (low c) h)),
    (abs_le.mp (OrbitReadings.signal k c (high c) h))]

theorem centered (u : b < x) :
    heat c J f x = (OrbitCurve.speed c f x - (J x⁻¹ - O.J)) * difference c f x := by
  have t := (differential k c u).2
  have i : OrbitCurve.speed c f x * difference c f x =
      thermal c f (low c) x - thermal c f (high c) x := div_mul_cancel₀ _ t.ne'
  rw [heat,PowerJump.change _ O.J,PowerJump.change _ O.J _ (f (low c) x),sub_mul _ _ (difference c f x),i]
  unfold difference signalAt thermal
  unfold Exponent.potential
  ring

theorem identity (u : b < x) :
    heat c J f x = (deriv (z O J) x - z O J x * x⁻¹) * relative c f x ∧
    heat c J f x = -x⁻¹ * deriv J x⁻¹ * difference c f x ∧
    0 < difference c f x ∧ |heat c J f x| ≤ PowerJump.jump O.R.s (J x⁻¹) x := by
  have o := k.positive.trans u
  have n := c.data.sep
  obtain ⟨r,s⟩ := differential k c u
  have i : HasDerivAt (z O J) (O.gap * OrbitCurve.speed c f x) x := by
    convert r.const_mul O.gap using 1
    ext y
    rw [z,OrbitReadings.center]
    ring
  have t := i.unique (OrbitExpansion.derivative k u)
  have m := mul_left_cancel₀ n.ne' t
  have v : heat c J f x = -x⁻¹ * deriv J x⁻¹ * difference c f x := by
    rw [centered k c u,m]
    ring
  refine ⟨?_,v,s,PowerJump.lower O.R.dim o (Nat.succ_pos _) (Nat.succ_pos _)
    ((point k u).1 (low c)).pure.1 ((point k u).1 (high c)).pure.1
    (period k c _ u) (period k c _ u)⟩
  rw [v,(OrbitExpansion.derivative k u).deriv,z,relative]
  field_simp
  ring

theorem asymptotic (l : Close (wave B (z O J)) (fun _ => d))
    (s : Close (wave B (deriv (z O J))) (fun _ => -B*d)) :
    Close (wave B (heat c J f)) (fun β => -(B + β⁻¹)*d) :=
  EnergyLaw.asymptotic (exchange k c)
    ((eventually_gt_atTop b).mono (fun _ e => (identity k c e).1)) l s

theorem signed (n : 0 < B) (e : d ≠ 0)
    (y : Close (wave B (heat c J f)) (fun β => -(B + β⁻¹)*d)) :
    ∀ᶠ β in atTop, d*heat c J f β < 0 ∧ 0 < d*deriv J β⁻¹ ∧
      0 < PowerJump.jump O.R.s (J β⁻¹) β ∧
      ¬ DifferentiableAt ℝ (fun x => Periodic.pressure O.R.s x (J β⁻¹)) β :=
  EnergyLaw.signed ((eventually_gt_atTop b).mono (fun _ x => (identity k c x).2)) n e y

end Dipolar.OrbitEnergy
