module

public import Continuum.TangentFit

/-!
# Cancellation on packets well inside a frequency patch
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
open Continuum.TangentFit (Fit test)
open Continuum.BalancedPair (Balanced)
open Continuum.PacketBound (Small)
namespace Continuum.PatchComparison

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D : Window E} {b : Scale} {p : ℕ → Problem D} {a ν : ℕ → E} {s : ℕ → ℝ}

variable {U : ℕ → Dom D →L[ℂ] Dom D}

def L (p : Problem D) (U : Dom D →L[ℂ] Dom D) := U * direct p * adjoint U
def R (p : Problem D) (U : Dom D →L[ℂ] Dom D) := adjoint U * reverse p * U

theorem balanced (p : Problem D) (U : Dom D →L[ℂ] Dom D) :
    Balanced (direct p) (reverse p) (L p U) (R p U) :=
  BalancedPair.sandwich (PlaneRows.diagonal D p.Γ) (mask D p.X) (mask D p.Y) _ _ _

structure Matches (b : Scale) (p : ℕ → Problem D) (a ν : ℕ → E)
    (U : ℕ → Dom D →L[ℂ] Dom D) : Prop where
  first : Models b (test D a) U (fun i => turn (p i) (ν i))
  second : Models b (test D a) (fun i => adjoint (U i)) (fun i => adjoint (turn (p i) (ν i)))

theorem primary_error (h : Control b p) (k : Fit b p a ν s)
    (m : Matches b p a ν U) :
    Rapid b (fun i => primaryOp (p i) (L (p i) (U i))
      (frame D (a i) (PacketFrame.origin D))) := by
  have l := (m.first.mul (TangentFit.direct_model h k)).mul m.second
  have x := TangentFit.x h a
  have y := TangentFit.y h a
  have t := ((x.mul (TangentFit.response_model h k)).mul y).sub (l.smul h.coefficient)
  have g := ((((TangentFit.right_model h k).mul x).mul t).mul y).mul (TangentFit.left_model h k)
  refine g.zero (fun i => ?_) h.origin
  rw [← FlatModel.forward (p i) (ν i) (s i) (k.normal i),Cross,sub_self,mul_zero,zero_mul,zero_mul]

theorem secondary_error (h : Control b p) (k : Fit b p a ν s)
    (m : Matches b p a ν U) :
    Rapid b (fun i => secondaryOp (p i) (R (p i) (U i))
      (frame D (a i) (PacketFrame.origin D))) := by
  have r := (m.second.mul (TangentFit.reverse_model h k)).mul m.first
  have x := TangentFit.x h a
  have y := TangentFit.y h a
  have t := r.sub (((y.mul (TangentFit.base_model h k)).mul x).smul h.coefficient)
  refine ((y.mul t).mul x).zero (fun i => ?_) h.origin
  rw [FlatModel.backward (p i) (ν i) (s i) (k.normal i),Cross,sub_self,mul_zero,zero_mul]

end Continuum.PatchComparison
