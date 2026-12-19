module

public import Continuum.WaveResponse

/-!
# An exact cancellation for the four-window trace error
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
open Continuum.WaveResponse (deformed forward)
open Continuum.BalancedPair (Balanced out back)
open Continuum.SeparableResponse (attenuation)
open Continuum.SquareFTC (unit)
namespace Continuum.WaveComparison

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (D X Y Z Γ : Window E)

def factor (z u v : ℝ) : ℂ := Real.sqrt (attenuation z u v)

def primary (z u v : ℝ) (L : Dom D →L[ℂ] Dom D) :=
  out (deformed D X Y Z Γ z u v) (potential D X Y Z z u v) (mask D X) (mask D Y)
    L (factor z u v)

def secondary (z u v : ℝ) (R : Dom D →L[ℂ] Dom D) :=
  back (projection D Γ) (mask D X) (mask D Y) R (factor z u v)

variable {D X Y Z Γ} {z u v : ℝ}

theorem square (h : -1 < z) (b : u ∈ unit) (c : v ∈ unit) :
    factor z u v ^ 2 = Complex.ofReal (attenuation z u v) := by
  have f := SeparableResponse.positive h b
  have g := SeparableResponse.positive h c
  rw [factor,← Complex.ofReal_pow,Real.sq_sqrt (show 0 ≤ attenuation z u v by
    unfold attenuation; positivity)]

theorem cancel (a : Cuts D X Y Z) (h : -1 < z) (b : u ∈ unit) (c : v ∈ unit)
    {χ L R : Dom D →L[ℂ] Dom D} {f : E → ℂ}
    (m : Acts χ f) (x : ∀ p ∈ X.region, f p = 1) (y : ∀ p ∈ Y.region, f p = 0)
    (g : Balanced (forward D X Y (projection D Γ))
      (forward D Y X (deformed D X Y Z Γ z u v)) L R) :
    current X Y Z Γ z u v - attenuation z u v • overlap X Y Γ =
      defect (expectation D Γ) χ (primary D X Y Z Γ z u v L) -
      factor z u v * defect (expectation D Γ) χ (secondary D X Y Γ z u v R) := by
  rw [← Complex.coe_smul,smul_eq_mul,← square h b c]
  exact BalancedPair.identity (PlaneRows.diagonal D Γ) (WaveResponse.solves Γ a h b c)
    (WaveMask.separate D X Y m x y) (WaveMask.commutes D X Y Z m z u v)
    (WaveResponse.resolvent Γ a z u v) (WaveResponse.base Γ a) g _

end Continuum.WaveComparison
