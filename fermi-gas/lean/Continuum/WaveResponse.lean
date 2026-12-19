module

public import Continuum.WaveMask

/-!
# Exact spatial trace formula before any boundary approximation
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open scoped Classical
open Continuum.TraceWeight (pair Represents)
open Continuum.TraceForm (Has)
open Continuum.TraceDefect (Diagonal Cross defect)
open Continuum.RowOperator (Family)
open Continuum.HilbertRows (Rows)
open Continuum.FourierRows (wave phase)
open Continuum.FourierTrace (transform)
open Continuum.Band (Window Dom kernel)
open Continuum.CompressionPair (pull push)
open Continuum.SpatialMask (mask)
open Continuum.PhaseModulation (shift)
open Continuum.CutTrace (Profile)
open Continuum.SignedDuality (spec weightOf)
open Continuum.DressedProjection (Solves Separates)
open Continuum.MixedWindow (Cuts mixed)
open Continuum.WindowHessian (current overlap)
open Continuum.Multipliers (Acts)
open Continuum.ZeroExtension (mark)
open Continuum.PlaneRows (fourier plane projection radius expectation)
open Continuum.WaveMask (potential pencil)
namespace Continuum.WaveResponse

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (D X Y Z Γ : Window E)

def deformed (z u v : ℝ) :=
  push (fourier D Γ) (ResolventPath.res (pencil X Y Z Γ z u v))

def forward (P : Dom D →L[ℂ] Dom D) :=
  Cross (mask D X) P (mask D Y)

variable {D X Y Z}

theorem trace (a : Cuts D X Y Z) (R : Dom Γ →L[ℂ] Dom Γ) :
    Has (forward D X Y (push (fourier D Γ) R) * forward D Y X (push (fourier D Γ) R))
      (weightOf X Γ (R*kernel Γ Y*R)) := by
  have x : X.region ⊆ D.region := fun _ h => a.inside (Or.inl (Or.inl h))
  have y : Y.region ⊆ D.region := fun _ h => a.inside (Or.inl (Or.inr h))
  have d : Represents (pull (fourier D Γ) (mask D X)) (weightOf X Γ) := by
    rw [WaveMask.compress D X Γ x]
    exact SignedDuality.represents X Γ
  rw [← WaveMask.compress D Y Γ y]
  intro I b
  exact CompressionPair.response (PlaneRows.square D Γ) (WaveMask.square D X)
    (WaveMask.square D Y) d R b

theorem resolvent (a : Cuts D X Y Z) (z u v : ℝ) :
    Has (forward D X Y (deformed D X Y Z Γ z u v) *
      forward D Y X (deformed D X Y Z Γ z u v)) (current X Y Z Γ z u v) :=
  trace Γ a _

theorem base (a : Cuts D X Y Z) :
    Has (forward D X Y (projection D Γ) * forward D Y X (projection D Γ))
      (overlap X Y Γ) := by
  have k : Has _ _ := trace Γ a 1
  rw [one_mul,mul_one,CompressionPair.push_one] at k
  exact @k

theorem solves (a : Cuts D X Y Z) {z u v : ℝ} (h : -1 < z) (b : u ∈ SquareFTC.unit)
    (c : v ∈ SquareFTC.unit) :
    Solves (projection D Γ) (deformed D X Y Z Γ z u v) (potential D X Y Z z u v) := by
  have d := WaveMask.invertible Γ a h b c
  rw [← WaveMask.all Γ a] at d
  rw [deformed,← WaveMask.all Γ a]
  exact CompressionPair.solved d

end Continuum.WaveResponse
