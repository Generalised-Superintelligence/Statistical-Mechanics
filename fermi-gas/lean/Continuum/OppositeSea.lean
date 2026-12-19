module

public import Continuum.LinearChange

/-!
# Position reversal for a sea without inversion symmetry
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical
open Continuum.EndpointShift (Tails)
open Continuum.ShiftIntegral (coefficient)
open Continuum.RealResolvent (test price)
open Continuum.RankBound (Cost)
open Continuum.CutTrace (Represents)
open Continuum.MixedReduction (Functional)
open Continuum.VarianceResolvent (variance)
open Continuum.EntropyBudget (Controlled)
open Continuum.Band (Window Dom kernel)
open Continuum.OrthogonalJoin (embed)
open scoped NNReal Pointwise ENNReal
open Continuum.Band (data)
open Continuum.UnitShell (tile)
open Continuum.ScaledMixed (scale)
open Continuum.CountKernel (unitMass)
open Continuum.TraceExcess (value excess weight)
open Continuum.VolumeTransport (Valid pull)
open Continuum.FourierRows (wave)
open scoped ComplexConjugate
open Continuum.FourierTrace (transform)
open Continuum.Band (finite)
open Continuum.CutTrace (Profile)
namespace Continuum.OppositeSea

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Γ : Window E} {q r α A B t : ℝ}

theorem opposite (f : Dom D) (p : E) :
    PhaseModulation.value f (-p) = conj (PhaseModulation.value (star f) p) := by
  rw [PhaseModulation.value,PhaseModulation.value,← integral_conj]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star f] with x h
  rw [map_mul,h,Pi.star_apply,← starRingEnd_apply,Complex.conj_conj,wave,wave,map_mul,
    Complex.conj_ofReal,FourierRows.phase,FourierRows.phase,inner_neg_left,neg_neg,
    ← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,
    neg_mul_neg]

theorem reflected (Γ : Window E) (f : Dom D) :
    (∫ p in (scale Γ (-1)).region, ‖PhaseModulation.value f p‖^2) =
      ‖transform (finite D) (finite Γ) (star f)‖^2 := by
  have t := VolumeTransport.integrate (ScalarChange.reflect Γ)
    (fun p => ‖PhaseModulation.value f p‖^2)
  rw [one_pow,inv_one,one_smul] at t
  rw [← t,← HilbertRows.square]
  apply integral_congr_ae
  filter_upwards [FourierTrace.integral_form (finite D) (finite Γ) (star f)] with p h
  change ‖PhaseModulation.value f ((-1:ℝ) • p)‖^2 = _
  rw [neg_one_smul,opposite,Complex.norm_conj,h]
  rfl

theorem gram (D Γ : Window E) :
    kernel D (scale Γ (-1)) = transform (finite Γ) (finite D) ∘L
      adjoint (transform (finite Γ) (finite D)) := by
  apply ContinuousLinearMap.coe_injective
  apply (ext_inner_map _ _).mp
  intro f
  let T := transform (finite Γ) (finite D)
  change ⟪kernel D (scale Γ (-1)) f,f⟫_ℂ = ⟪T (adjoint T f),f⟫_ℂ
  have h := FourierPairing.reverse (finite D) (finite Γ) (star f)
  rw [star_star] at h
  dsimp only [T]
  rw [Band.diagonal,reflected,← adjoint_inner_right,h,inner_self_eq_norm_sq_to_K,
    FourierPairing.length,Complex.ofReal_pow]
  rfl

theorem intertwine (Γ : Window E) (f : Dom D) :
    kernel D (scale Γ (-1)) (star f) = star (kernel D Γ f) := by
  rw [gram,comp_apply,FourierPairing.reverse]
  have h := FourierPairing.reverse (finite Γ) (finite D)
    (star (transform (finite D) (finite Γ) f))
  rw [star_star] at h
  rw [Band.kernel,FourierTrace.correlation,comp_apply,h,star_star]

end Continuum.OppositeSea
