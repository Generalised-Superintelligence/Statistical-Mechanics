module

public import Continuum.FrameModel

/-!
# Replacing the curved boundary by a tangent on a packet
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
namespace Continuum.TangentResponse

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {b : Scale} {f g : ℕ → Full E} {a : ℕ → E}
variable {U V : ℕ → Set E} {p q : ℕ → ℝ} {c : ℕ → ℂ}

variable {A B : ℕ → Full E →L[ℂ] Full E}

variable {ν : ℕ → E} {s : ℕ → ℝ}

variable (D : Window E)

variable {Q V₀ : ℕ → Dom D →L[ℂ] Dom D}

theorem model (Γ : ℕ → Window E)
    (h : ∀ i, Solves (projection D (Γ i)) (Q i) (V₀ i))
    (q : Poly b Q) (v : Poly b V₀)
    (o : Spatial b (fun _ => cut D.region)) (w : Spatial b A)
    (m : ∀ i, adjoint (A i) = A i) (k : ∀ i, cut D.region * A i = A i)
    (e : ∀ i x, V₀ i (frame D (a i) x) = frame D (a i) (A i x))
    (l : Movable b f) (j : ∀ i, Data (f i) (p i))
    (r : Poly b (fun i => Real.exp (p i/2)))
    (t : ∀ i, Acts (1 + A i) (ExponentialLimit.field (f i)))
    (n : ∀ i, ν i ≠ 0)
    (d : BandError.Close b (fun i => moved (occupied (Γ i)) (a i))
      (fun i => lower (ν i) (s i))) :
    Models b (fun i => frame D (a i)) Q
      (fun i => response (ν i) (s i) (f i) * cut D.region) := by
  have y := FrameModel.frequency_projection D Γ o (fun _ => HardySplit.measurable _ _) d
  have z (i : ℕ) := ModelResponse.cutoff
    (FlatResponse.theorem_one (n i) (j i) (t i) (m i) (s i)) (k i)
  exact ModelResponse.models h z e y v q
    (fun g => PhaseFamily.regular l n j r s (g.spatial o)) (Preserves.spatial w)

end Continuum.TangentResponse
