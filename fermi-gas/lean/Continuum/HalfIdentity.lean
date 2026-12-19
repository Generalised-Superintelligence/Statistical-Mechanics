module

public import Continuum.HalfDifference
public import Continuum.OffBandFormIdentity
public import Continuum.HalfLocalTrace

/-!
# Exact conjugation of the half-line occupation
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
namespace Continuum.HalfIdentity

local notation "Γ" => (reference ℝ)
local notation "Op" => (Dom Γ →L[ℂ] Dom Γ)

/-- The derivative of the phase difference is the defect of the
half-line projection, integrated over the complement of the band. -/
theorem differential : HalfFlow.Weak flow velocity := by
  intro t f g a b
  rw [velocity,HalfPhase.drift,OffBandForm.half_form _ _
    (HalfPhase.stable a t) (HalfPhase.stable b t)]
  exact HalfDifference.derivative a b t

theorem identity (v : ℝ) :
    ((1+tilt v) • half) * ResolventPath.res (tilt v • half) =
      adjoint (U v) * half * U v := by
  simpa only [occupation,sub_add_cancel,flow] using
    congrArg (fun T : Op => T+half) (HalfFlow.occupation differential v)

theorem form (v : ℝ) (f g : Dom Γ) (a : Test f) (b : Test g) :
    ⟪f,occupation v g⟫_ℂ = ∫ z, changeKernel v z * vector f g z ∂square := by
  rw [HalfFlow.occupation differential,HalfDifference.form a b]

theorem trace {R : ℝ} (p : 0 < R) (v : ℝ) :
    two R v = ∫ z, changeKernel v z * sineKernel R z ∂square :=
  HalfLocalTrace.formula p (occupation v) (changeKernel v) (HalfKernel.finite v) (form v)

end Continuum.HalfIdentity
