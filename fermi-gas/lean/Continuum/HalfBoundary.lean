module

public import Continuum.HalfSymmetry
public import Continuum.HalfIdentity

/-!
# Exact evaluation of the centered half-line trace
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate InnerProductSpace
open scoped Real
open Continuum.Band (Dom kernel)
open Continuum.RoundWindow (reference)
open Continuum.IntervalHalf (half)
open Continuum.OffBandLog (band ell divided)
open Continuum.HalfPhase (μ square Test twist U flow)
open Continuum.TiltBound (tilt)
open Continuum.IntervalShells (segment)
open Continuum.HalfKernel (changeKernel motion rate speed vector)
open Continuum.HalfOscillation (oscillation)
open Continuum.HalfFlow (velocity)
open Continuum.HalfKernel (angle)
open Continuum.HalfLocalTrace (sineKernel)
open Continuum.HalfOccupation (two both occupation)
open Continuum.IntervalOscillation (boundary)
open Continuum.HalfSymmetry (term)
namespace Continuum.HalfBoundary

variable {R : ℝ}

def sum (v R : ℝ) (z : ℝ × ℝ) := term v R z + term v R z.swap

theorem finite (v : ℝ) (p : 0 < R) : Integrable (sum v R) square := by
  have i : Integrable (term v R) square :=
    HalfLocalTrace.sine_integrable p _ (HalfKernel.finite v)
  exact i.add (Measure.measurePreserving_swap.integrable_comp_of_integrable i)

theorem both_sides (v : ℝ) (p : 0 < R) :
    (∫ z, sum v R z ∂square) = 2 * two R v := by
  have i : Integrable (term v R) square :=
    HalfLocalTrace.sine_integrable p _ (HalfKernel.finite v)
  have j : Integrable (fun z => term v R z.swap) square :=
    Measure.measurePreserving_swap.integrable_comp_of_integrable i
  unfold sum
  rw [integral_add i j,integral_prod_swap,HalfIdentity.trace p,two_mul]
  rfl

theorem combine (v R : ℝ) (z : ℝ × ℝ) :
    sum v R z - ↑v * sum 1 R z =
      Complex.ofReal ((1/π^2) * ChordSquare.integrand v R z.1 z.2) := by
  rw [sum,sum,HalfSymmetry.paired,HalfSymmetry.paired,
    ← Complex.ofReal_mul,← Complex.ofReal_sub,ChordSquare.integrand,ChordPhase.phase,angle,one_mul]
  congr 1
  ring

theorem identity (p : 0 < R) (v : ℝ) :
    2 * (two R v - (v:ℂ)*two R 1) = ↑(boundary v R) := by
  rw [mul_sub,mul_left_comm 2 (v:ℂ),← both_sides v p,← both_sides 1 p,
    ← integral_const_mul,← integral_sub (finite v p) ((finite 1 p).const_mul (v:ℂ))]
  simp_rw [combine]
  rw [integral_complex_ofReal,integral_const_mul,square,μ,HalfPhase.region,
    ← ChordSquare.formula_unconditional v R]
  exact congrArg (fun t : ℝ => Complex.ofReal (1/π^2 * t))
    (integral_prod _ (ChordSquare.integrable v R))

#print axioms HalfIdentity.identity
#print axioms identity

end Continuum.HalfBoundary
