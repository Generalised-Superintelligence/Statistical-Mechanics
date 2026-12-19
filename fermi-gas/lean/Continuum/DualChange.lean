module

public import Continuum.VolumeTransport

/-!
# Dual changes of variables for the two Fermi windows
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
namespace Continuum.DualChange

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Γ : Window E} {q r α A B t : ℝ}

variable {e : E ≃ᵐ E} {a : ℝ}

variable {s : E ≃ᵐ E}

/-- Duality of two linear changes expressed solely in terms of the phase. -/
def Paired (e s : E ≃ᵐ E) := ∀ p x, ⟪s p,x⟫_ℝ = ⟪p,e x⟫_ℝ

theorem amplitude (h : Valid D X e a) (w : Paired e s) (f : Dom X) (p : E) :
    PhaseModulation.value (pull h f) (s p) = (a:ℂ)⁻¹ * PhaseModulation.value f p := by
  have n := Complex.ofReal_ne_zero.mpr h.pos.ne'
  calc
    _ = ∫ x in D.region, (a:ℂ) * (wave p (e x) * f (e x)) := by
      apply integral_congr_ae
      filter_upwards [VolumeTransport.action h f] with x t
      rw [t,wave,wave,FourierRows.phase,FourierRows.phase,w p x]
      ring
    _ = _ := by
      rw [integral_const_mul,VolumeTransport.integrate h (fun y => wave p y * f y),
        Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow,PhaseModulation.value]
      field_simp

theorem diagonal (h : Valid D X e a) (k : Valid Γ Y s a) (w : Paired e s) (f : Dom X) :
    (∫ p in Y.region, ‖PhaseModulation.value (pull h f) p‖^2) =
      ∫ p in Γ.region, ‖PhaseModulation.value f p‖^2 := by
  have p := h.pos
  have j := VolumeTransport.integrate k (fun p => ‖PhaseModulation.value (pull h f) p‖^2)
  simp_rw [amplitude h w,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos p,mul_pow, inv_pow] at j
  rw [integral_const_mul,smul_eq_mul] at j
  exact mul_left_cancel₀ (by positivity : (a^2)⁻¹ ≠ 0) j.symm

theorem conjugate (h : Valid D X e a) (k : Valid Γ Y s a) (w : Paired e s) :
    embed (adjoint (pull h)) (kernel D Y) = kernel X Γ := by
  rw [embed,adjoint_adjoint]
  apply ContinuousLinearMap.coe_injective
  apply (ext_inner_map _ _).mp
  intro f
  change ⟪adjoint (pull h) (kernel D Y (pull h f)),f⟫_ℂ = ⟪kernel X Γ f,f⟫_ℂ
  rw [adjoint_inner_left,Band.diagonal,Band.diagonal,diagonal h k w]

theorem transfer (h : Valid D X e a) (k : Valid Γ Y s a) (w : Paired e s) (p : 0 < α) :
    value α X Γ = value α D Y := by
  have j := CutTrace.isometry (adjoint (pull h)) (VolumeTransport.preserves h)
    (Band.represents D Y)
  rw [conjugate h k w] at j
  exact TraceExcess.unique p (Band.represents _ _) j

end Continuum.DualChange
