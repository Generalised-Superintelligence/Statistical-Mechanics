module

public import Continuum.WavePrice
public import Continuum.TangentResponse

/-!
# Bounds for the actual three-window projection and its resolvent
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace FourierTransform
open scoped ComplexConjugate InnerProductSpace FourierTransform SchwartzMap Classical Pointwise
open Continuum.Multipliers (Acts)
open Continuum.ZeroExtension (mark)
open Continuum.FourierRows (phase wave)
open Metric
open Continuum.WholeSpace (Full translate reflect angular frequency modulate)
open Continuum.BoundedMultiplier (op Bound)
open Continuum.SpatialCut (cut)
open Continuum.FrequencyCut (band moved)
open Continuum.BandSupport (InBand)
open scoped ENNReal
open Continuum.BallMean (smooth mass)
open Continuum.Rates (Scale Poly Rapid)
open Continuum.SmoothFamily (Movable)
open Continuum.MultiplierFamily (Spatial)
open Continuum.RegularPacket (Regular)
open Continuum.HardySplit (lower)
open Continuum.HardyLog (Data part first)
open Continuum.LipFamily (LipschitzOn)
open Continuum.FlatPhase (spin rotation)
open Continuum.FlatResponse (response)
open Continuum.PacketModel (Models Preserves)
open Continuum.DressedProjection (Solves left right)
open Continuum.Band (Window Dom)
open Continuum.PlaneRows (plane fourier projection)
open Continuum.ZeroExtension (pad)
open Continuum.CountKernel (unitMass)
open Continuum.SpatialMask (mask)
open Continuum.AngularBand (occupied)
open Continuum.PacketFrame (frame compress)
open Continuum.SquareFTC (unit)
open Continuum.RealResolvent (price)
open Continuum.WaveComparison (factor primary secondary)
open Continuum.MixedWindow (Cuts mixed)
open Continuum.WaveMask (pencil potential)
open Continuum.WaveResponse (deformed forward)
open Continuum.FlatPhase (amplitude)
open Continuum.SeparableResponse (attenuation)
open Continuum.SignedDuality (spec)
open Continuum.TraceDefect (Cross)
namespace Continuum.ResponseNorm

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Z Γ : Window E} {z u v : ℝ}

theorem inverse {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (p : PencilBound.Effect A) (h : -1 < z) :
    ‖ResolventPath.res (z • A)‖ ≤ price z := by
  apply opNorm_le_bound _ (WavePrice.positive h).le
  intro x
  let y := ResolventPath.res (z • A) x
  change ‖y‖ ≤ _
  have e : (1+z • A : H →L[ℂ] H) y = x :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel (1+z • A) (PencilBound.invertible p h)) x
  have a := (PencilBound.form p y z).trans (norm_inner_le_norm _ _)
  rw [e] at a
  rcases (norm_nonneg y).eq_or_lt with w|w
  · rw [← w]
    exact mul_nonneg (WavePrice.positive h).le (norm_nonneg _)
  have d : ‖y‖ * PencilBound.lower z ≤ ‖x‖ :=
    le_of_mul_le_mul_right (by rw [mul_right_comm,← pow_two]; exact a) w
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (WavePrice.inverse h) (norm_nonneg x))
  rwa [le_inv_mul_iff₀ (PencilBound.positive h),mul_comm]

theorem contraction (D Γ : Window E) : ‖fourier D Γ‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact FourierContraction.contraction Γ.measurable (Band.finite Γ) (Band.finite D) _

theorem bound (a : Cuts D X Y Z) (Γ : Window E)
    (h : -1 < z) (b : u ∈ unit) (c : v ∈ unit) :
    ‖deformed D X Y Z Γ z u v‖ ≤ price z := by
  have m := SignedDuality.effect (MixedWindow.combined X Y Z) Γ
  rw [WindowHessian.combined_eq a Γ] at m
  have w := inverse (PencilBound.triple (spec X Γ) (spec Y Γ) (spec Z Γ)
    (fun x => (m x).2) b c) h
  have g := contraction D Γ
  rw [deformed,CompressionPair.push,pencil]
  refine (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) g).trans ?_)
  refine (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans w)
  rw [adjoint.norm_map]
  exact g

theorem weight (D X Y Z : Window E) (h : -1 < z) (b : u ∈ unit) (c : v ∈ unit) :
    ‖potential D X Y Z z u v‖ ≤ price z * 3 := by
  rw [potential,norm_smul,Real.norm_eq_abs]
  refine mul_le_mul (WavePrice.parameter h) ?_ (norm_nonneg _) (WavePrice.positive h).le
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg b.1,Real.norm_of_nonneg c.1]
  have l := (mul_le_of_le_one_left (norm_nonneg _) b.2).trans (SpatialMask.bound D X)
  have r := (mul_le_of_le_one_left (norm_nonneg _) c.2).trans (SpatialMask.bound D Y)
  linarith [SpatialMask.bound D Z]

theorem sandwich (D X Y : Window E) (P : Dom D →L[ℂ] Dom D) :
    ‖forward D X Y P‖ ≤ ‖P‖ := by
  rw [forward,Cross]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (SpatialMask.bound D Y)).trans ?_)
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (SpatialMask.bound D X))

end Continuum.ResponseNorm
