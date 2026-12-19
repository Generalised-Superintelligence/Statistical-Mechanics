module

public import Dipolar.OrbitSlopes

/-!
# Differentiating the displacement along coexistence
-/

@[expose] public section
noncomputable section
open Filter Topology Set Real
open Dipolar.SpinCutoff Dipolar.ThermalArc Dipolar.StripeLimit Dipolar.UniformDeletion
open Thermal Thermal.SquareSignal Thermal.Pure Thermal.Periodic Thermal.TwinSlopes
open Thermal.EnergyProfile Thermal.PairReading Thermal.Clapeyron
open scoped Classical
open Dipolar.OrbitSlopes
namespace Dipolar.OrbitCurve

variable {O : OrbitPair} {c : O.Setup} {w : ℝ → ℝ} {a B x : ℝ} {f : O.Label → Laws}

def speed (c : O.Setup) (f : O.Label → Laws) :=
  velocity (thermal c f (low c)) (thermal c f (high c))
    (signalAt c f (low c)) (signalAt c f (high c))

def path (O : OrbitPair) (w : ℝ → ℝ) := Cooling.curve O.J 1 (displacement O w)

variable (p : Track c w a B) (s : Sample c w f)
include p s

theorem common_energy : baseEnergy c (low c) = baseEnergy c (high c) :=
  Clapeyron.zero_gap (OrbitSlopes.planes p s) (Cooling.decay p.decay (fun _ => OrbitSlopes.location p)).1
    (TangentCurve.limit p.decay (fun _ => OrbitSlopes.horizontal p s _))
    (TangentCurve.limit p.decay (fun _ => OrbitSlopes.horizontal p s _))
    (TangentCurve.limit p.decay (fun _ => OrbitSlopes.vertical p s _))
    (TangentCurve.limit p.decay (fun _ => OrbitSlopes.vertical p s _))

theorem bound (u : x ∈ Ioi B) :
    |speed c f x| ≤ (8*strength O.R.s O.J / O.gap) * exp (-(a*x)) := by
  have r := OrbitSlopes.horizontal p s (high c) u
  rw [← common_energy p s] at r
  refine (Clapeyron.speed (OrbitSlopes.planes p s) u
    (OrbitSlopes.horizontal p s (low c) u) r).trans (le_of_eq ?_)
  have d := c.data.sep
  field_simp
  ring

theorem derivative (u : x ∈ Ioi B) : HasDerivAt (displacement O w) (speed c f x) x :=
  Clapeyron.derivative (OrbitSlopes.planes p s) u
    (energy_continuous (OrbitSlopes.varies p s _ x u) _ _)
    (energy_continuous (OrbitSlopes.varies p s _ x u) _ _)
    (response_continuous (OrbitSlopes.varies p s _ x u) _)
    (response_continuous (OrbitSlopes.varies p s _ x u) _)

theorem continuous : ContinuousOn (speed c f) (Ioi B) :=
  fun x u => (Clapeyron.regular (OrbitSlopes.planes p s) u
    (energy_continuous (OrbitSlopes.varies p s _ x u) _ _)
    (energy_continuous (OrbitSlopes.varies p s _ x u) _ _)
    (response_continuous (OrbitSlopes.varies p s _ x u) _)
    (response_continuous (OrbitSlopes.varies p s _ x u) _)).continuousWithinAt

theorem regular : ContDiffOn ℝ 1 (path O w) (Ico 0 B⁻¹) :=
  Cooling.regular _ _ p.positive (Cooling.decay p.decay (fun _ => OrbitSlopes.location p)).1
    (Cooling.decay p.decay (fun _ => bound p s)).2 (fun _ => derivative p s) (continuous p s)

omit s in
theorem flat : HasDerivWithinAt (path O w) 0 (Ico 0 B⁻¹) 0 :=
  Cooling.derivative_zero _ _ (Cooling.decay p.decay (fun _ => OrbitSlopes.location p)).1 _

theorem jump (u : x ∈ Ioi B) :
    let J := OrbitSlopes.exchange O w x
    0 < x*(O.gap-16*exp (-(a*x))) ∧
    x*(O.gap-16*exp (-(a*x))) ≤
      derivWithin (pressure O.R.s x) (Ioi J) J - derivWithin (pressure O.R.s x) (Iio J) J ∧
    ¬ DifferentiableAt ℝ (pressure O.R.s x) J := by
  have b := p.positive.trans u
  have d := OrbitSlopes.branch p s (low c) u
  have e := OrbitSlopes.branch p s (high c) u
  have z := Kink.jump O.R.dim b d.pure.1 e.pure.1 d.pin e.pin (Nat.succ_pos c.n)
    (Nat.succ_pos c.n) (OrbitSignal.repeats (c.period _ (low c).property))
      (OrbitSignal.repeats (c.period _ (high c).property))
  rw [OrbitSignal.separation c,← two_mul,← mul_assoc (8:ℝ),show (8:ℝ)*2=16 by norm_num] at z
  have h : 0 < x*(O.gap-16*exp (-(a*x))) :=
    mul_pos b (by linarith only [p.small x u,exp_pos (-(a*x))])
  refine ⟨h,z,fun r => ?_⟩
  rw [r.derivWithin (uniqueDiffWithinAt_Ioi _),r.derivWithin (uniqueDiffWithinAt_Iio _),
    sub_self] at z
  exact h.not_ge z

end Dipolar.OrbitCurve
