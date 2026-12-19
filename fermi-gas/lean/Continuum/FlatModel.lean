module

public import Continuum.SeaFamily

/-!
# Exact identities for the two off-diagonal blocks of a tangent model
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
namespace Continuum.FlatModel

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Z Γ : Window E} {z u v : ℝ}

variable (p : Problem D) (ν : E) (s : ℝ)

def plain (D : Window E) (ν : E) (s : ℝ) := band (lower ν s) * cut D.region
def dressed := response ν s (logField p) * cut D.region
def turn := rotation ν (logField p)
def x := cut p.X.region
def y := cut p.Y.region

theorem restrict (h : X.region ⊆ D.region) : cut D.region * cut X.region = cut X.region := by
  refine Multipliers.unique (Multipliers.congr (Multipliers.product (SpatialCut.acts D.measurable)
    (SpatialCut.acts X.measurable)) ?_) (SpatialCut.acts X.measurable)
  refine ae_of_all _ fun t => ?_
  by_cases j : t ∈ X.region
  · simp [mark,j,h j]
  simp [mark,j]

theorem block {S : Full E →L[ℂ] Full E} {Y : Window E} (h : Y.region ⊆ D.region)
    (X : Full E →L[ℂ] Full E) : Cross X (S*cut D.region) (cut Y.region) = X*S*cut Y.region := by
  rw [Cross,mul_assoc,mul_assoc,restrict h,← mul_assoc]

theorem forward (n : ν ≠ 0) :
    Cross (x p) (dressed p ν s) (y p) =
    gain p • (turn p ν * Cross (x p) (plain D ν s) (y p) * adjoint (turn p ν)) := by
  rw [y,dressed,plain,block (MarkedSea.y_inside p),block (MarkedSea.y_inside p)]
  exact WindowLog.transfer p.cuts p.positive p.first p.second n s

theorem backward (n : ν ≠ 0) :
    adjoint (turn p ν) * Cross (y p) (dressed p ν s) (x p) * turn p ν =
    gain p • Cross (y p) (plain D ν s) (x p) := by
  rw [x,dressed,plain,block (MarkedSea.x_inside p),block (MarkedSea.x_inside p),
    y,logField,WindowLog.reverse p.cuts p.positive p.first p.second n]
  apply ContinuousLinearMap.ext
  intro w
  have u := (FlatPhase.unitary ν (logField p)).1
  change adjoint (turn p ν) ((gain p • (turn p ν *
    (cut p.Y.region * band (lower ν s) * cut p.X.region) *
    adjoint (turn p ν))) (turn p ν w)) = _
  simp only [_root_.smul_apply,mul_apply_eq_comp,map_smul,turn,u]

end Continuum.FlatModel
