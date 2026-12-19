module

public import Continuum.HalfKernel
public import Continuum.HalfOscillation
public import Continuum.HalfFinite
public import Continuum.HalfFlow

/-!
# An absolutely convergent form of the half-line difference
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
namespace Continuum.HalfDifference

local notation "Γ" => (reference ℝ)
local notation "Op" => (Dom Γ →L[ℂ] Dom Γ)

variable {f g : Dom Γ} {s : ℝ}

theorem truncate (a : Test f) (b : Test g) (v : ℝ) (k : 0 < s) :
    ⟪U v f,kernel Γ (segment 0 s) (U v g)⟫_ℂ - ⟪f,kernel Γ (segment 0 s) g⟫_ℂ =
      (∫ z, changeKernel v z * vector f g z ∂square) -
      (∫ z, oscillation s z * (changeKernel v z * vector f g z) ∂square) := by
  have d := HalfKernel.pair a b (HalfKernel.finite v)
  rw [HalfFinite.form k,HalfFinite.form k,
    ← integral_sub (HalfFinite.integrable k (U v f) (U v g)) (HalfFinite.integrable k f g),
    ← integral_sub d (HalfOscillation.finite d s)]
  apply integral_congr_ae
  filter_upwards [HalfKernel.twisted v f g] with z h
  change HalfFinite.factor s z.1 z.2 * vector (U v f) (U v g) z -
    HalfFinite.factor s z.1 z.2 * vector f g z = _
  rw [h]
  unfold HalfFinite.factor changeKernel HalfOscillation.oscillation
  ring

theorem form (a : Test f) (b : Test g) (v : ℝ) :
    ⟪f,(flow v - half) g⟫_ℂ = ∫ z, changeKernel v z * vector f g z ∂square := by
  have c (x y : Dom Γ) : Tendsto (fun s => ⟪x,kernel Γ (segment 0 s) y⟫_ℂ)
      atTop (𝓝 ⟪x,half y⟫_ℂ) :=
    ((innerSL ℂ x).continuous.tendsto _).comp (IntervalHalf.strong y)
  have d := (tendsto_const_nhds (x := ∫ z, changeKernel v z * vector f g z ∂square)).sub
    (HalfOscillation.decay (fun z => changeKernel v z * vector f g z))
  rw [sub_zero] at d
  rw [sub_apply,inner_sub_right,HalfPhase.entry]
  exact tendsto_nhds_unique_of_eventuallyEq ((c (U v f) (U v g)).sub (c f g)) d
    ((eventually_gt_atTop (0:ℝ)).mono fun _ h => truncate a b v h)

theorem derivative (a : Test f) (b : Test g) (v : ℝ) :
    HasDerivAt (fun t => ⟪f,flow t g⟫_ℂ)
      (∫ z, ↑(speed z) * vector (U v f) (U v g) z ∂square) v := by
  have i : (∫ z, ↑(speed z) * vector (U v f) (U v g) z ∂square) =
      ∫ z, rate v z * vector f g z ∂square := by
    apply integral_congr_ae
    filter_upwards [HalfKernel.twisted v f g] with z h
    rw [h,rate,mul_assoc]
  rw [i]
  refine ((HalfKernel.differentiate a b v).add_const ⟪f,half g⟫_ℂ).congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_)
  beta_reduce
  rw [← form a b t,sub_apply,inner_sub_right,sub_add_cancel]

end Continuum.HalfDifference
