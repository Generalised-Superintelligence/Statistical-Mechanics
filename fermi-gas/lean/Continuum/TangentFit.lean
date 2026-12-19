module

public import Continuum.FlatModel

/-!
# Comparing projected and deformed operators in the same frame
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
open Continuum.WindowVariation (Variation vector)
open Continuum.WavePrice (logWeight)
open Continuum.WindowLog (label logarithm)
open Continuum.FullPotential (operator)
open Continuum.MarkedSea (Problem cost gain base actual localWeight globalWeight logField
  direct reverse primaryOp secondaryOp Target)
open Continuum.SeaFamily (Control)
open Continuum.FlatModel (plain dressed turn)
namespace Continuum.TangentFit

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D : Window E} {b : Scale} {p : ℕ → Problem D} {a ν : ℕ → E} {s : ℕ → ℝ}

variable {U : ℕ → Dom D →L[ℂ] Dom D}

structure Fit (b : Scale) (p : ℕ → Problem D) (a ν : ℕ → E) (s : ℕ → ℝ) : Prop where
  normal : ∀ i, ν i ≠ 0
  agree : BandError.Close b (fun i => moved (occupied (p i).Γ) (a i))
    (fun i => lower (ν i) (s i))

abbrev test (D : Window E) (a : ℕ → E) := fun i => frame D (a i)

theorem base_model (h : Control b p) (k : Fit b p a ν s) :
    Models b (test D a) (fun i => base (p i)) (fun i => plain D (ν i) (s i)) :=
  FrameModel.frequency_projection D (fun i => (p i).Γ) h.frame
    (fun _ => HardySplit.measurable _ _) k.agree

theorem response_model (h : Control b p) (k : Fit b p a ν s) :
    Models b (test D a) (fun i => actual (p i)) (fun i => dressed (p i) (ν i) (s i)) :=
  TangentResponse.model D (fun i => (p i).Γ) (fun i => MarkedSea.solve (p i))
    h.actualSize h.localSize h.frame h.weight
    (fun i => FullPotential.self_adjoint (p i).cuts _ _ _)
    (fun i => FullPotential.cutoff (p i).cuts _ _ _)
    (fun _ _ => FullPotential.commute _ _ _ _ _ _ _ _ _)
    h.logarithm (fun i => MarkedSea.log_bound (p i)) h.exp
    (fun i => MarkedSea.acts (p i)) k.normal k.agree

theorem weight_model (h : Control b p) (a : ℕ → E) :
    Models b (test D a) (fun i => localWeight (p i)) (fun i => globalWeight (p i)) :=
  PacketModel.exact_model h.localSize (Preserves.spatial h.weight)
    (fun _ _ => FullPotential.commute _ _ _ _ _ _ _ _ _)

theorem x (h : Control b p) (a : ℕ → E) :
    Models b (test D a) (fun i => mask D (p i).X) (fun i => FlatModel.x (p i)) :=
  FrameModel.label D (fun i => (p i).X) a h.x

theorem y (h : Control b p) (a : ℕ → E) :
    Models b (test D a) (fun i => mask D (p i).Y) (fun i => FlatModel.y (p i)) :=
  FrameModel.label D (fun i => (p i).Y) a h.y

theorem right_model (h : Control b p) (k : Fit b p a ν s) :
    Models b (test D a) (fun i => right (actual (p i)) (localWeight (p i)))
      (fun i => right (dressed (p i) (ν i) (s i)) (globalWeight (p i))) :=
  (Models.identity _ _).sub ((weight_model h a).mul (response_model h k))

theorem left_model (h : Control b p) (k : Fit b p a ν s) :
    Models b (test D a) (fun i => left (actual (p i)) (localWeight (p i)))
      (fun i => left (dressed (p i) (ν i) (s i)) (globalWeight (p i))) :=
  (Models.identity _ _).sub ((response_model h k).mul (weight_model h a))

theorem direct_model (h : Control b p) (k : Fit b p a ν s) :
    Models b (test D a) (fun i => direct (p i))
      (fun i => Cross (FlatModel.x (p i)) (plain D (ν i) (s i)) (FlatModel.y (p i))) :=
  ((x h a).mul (base_model h k)).mul (y h a)

theorem reverse_model (h : Control b p) (k : Fit b p a ν s) :
    Models b (test D a) (fun i => reverse (p i))
      (fun i => Cross (FlatModel.y (p i)) (dressed (p i) (ν i) (s i)) (FlatModel.x (p i))) :=
  ((y h a).mul (response_model h k)).mul (x h a)

end Continuum.TangentFit
