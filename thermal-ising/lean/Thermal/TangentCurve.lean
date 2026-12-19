module

public import Thermal.TwinSlopes

/-!
# From continuous pair readings to a continuously differentiable curve

The displacements decay exponentially at both ends of an inverse
temperature interval of length one. The supporting inequalities
there identify the common ground energy. This gives an exponential
bound for the derivative as well.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Real
open Thermal.SquareSignal Thermal.StripeSignal Thermal.Crossing
open Thermal.PairReading Thermal.EnergyProfile Thermal.Clapeyron Thermal.TwinSlopes
namespace Thermal.TangentCurve

def varies (B : ℝ) (μ : Laws) :=
  ∀ x ∈ Ioi B, ∀ i j, ContinuousAt (fun y => corr (μ y) i j) x

def speed (J₀ : ℝ) (h : ℕ) (μ ν : Laws) :=
  velocity (first J₀ h μ) (first J₀ (h+1) ν) (second h μ) (second (h+1) ν)

variable {a B J₀ x : ℝ} {h : ℕ} {t : Bool} {J : ℝ → ℝ} {μ ν : Laws}

theorem limit {z : ℝ → ℝ} {C L : ℝ} (v : 0 < a)
    (m : ∀ x ∈ Ioi B, |z x-L| ≤ C*exp (-(a*x))) : Tendsto z atTop (𝓝 L) := by
  have y := (Cooling.decay (z := fun x => z x-L) v m).1.add_const L
  simpa only [zero_add,sub_add_cancel] using y

variable (p : Arc a B J₀ h t J μ ν)
include p

theorem common_energy : base J₀ h t = base J₀ (h+1) t :=
  Clapeyron.zero_gap (planes p) (Cooling.decay p.decay p.displacement).1
    (limit p.decay (fun _ => horizontal p.left J₀))
    (limit p.decay (fun _ => horizontal p.right J₀))
    (limit p.decay (fun _ => vertical p.left))
    (limit p.decay (fun _ => vertical p.right))

theorem bound (u : x ∈ Ioi B) :
    |speed J₀ h μ ν x| ≤ (8*ExchangeTest.normRow J₀ / separation h) * exp (-(a*x)) := by
  have r := horizontal p.right J₀ u
  rw [← common_energy p] at r
  refine (Clapeyron.speed (planes p) u (horizontal p.left J₀ u) r).trans (le_of_eq ?_)
  have d := (separation_bounds p.left.width).1
  field_simp
  ring

variable (f : varies B μ) (g : varies B ν)
include f g

theorem derivative (u : x ∈ Ioi B) : HasDerivAt (center J₀ J) (speed J₀ h μ ν x) x :=
  Clapeyron.derivative (planes p) u (energy_continuous (f x u) (Specification.dipolar J₀) _)
    (energy_continuous (g x u) (Specification.dipolar J₀) _) (response_continuous (f x u) _)
    (response_continuous (g x u) _)

theorem continuous : ContinuousOn (speed J₀ h μ ν) (Ioi B) :=
  fun x u => (Clapeyron.regular (planes p) u (energy_continuous (f x u) (Specification.dipolar J₀) _)
    (energy_continuous (g x u) (Specification.dipolar J₀) _) (response_continuous (f x u) _)
    (response_continuous (g x u) _)).continuousWithinAt

theorem regular :
    ContDiffOn ℝ 1 (Cooling.curve J₀ 1 (center J₀ J)) (Ico 0 B⁻¹) :=
  Cooling.regular _ _ p.positive (Cooling.decay p.decay p.displacement).1
    (Cooling.decay p.decay (fun _ => bound p)).2 (fun _ => derivative p f g) (continuous p f g)

omit f g in
theorem flat :
    HasDerivWithinAt (Cooling.curve J₀ 1 (center J₀ J)) 0 (Ico 0 B⁻¹) 0 :=
  Cooling.derivative_zero J₀ _ (Cooling.decay p.decay p.displacement).1 _

omit f g p in
theorem positive (J₀ : ℝ) (J : ℝ → ℝ) {T : ℝ} (u : 0 < T) :
    Cooling.curve J₀ 1 (center J₀ J) T = J T⁻¹ := by
  rw [Cooling.curve,TwinSlopes.center,SupportVector.offset,div_one,← mul_assoc,mul_inv_cancel₀ u.ne',one_mul]
  ring

end Thermal.TangentCurve
