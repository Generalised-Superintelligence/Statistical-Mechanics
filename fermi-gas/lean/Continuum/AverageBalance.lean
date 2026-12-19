module

public import Continuum.FiniteAverage

/-!
# Averaging preserves both sides of trace cancellation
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
open Continuum.PatchComparison (L R Matches)
open Continuum.FiniteAverage (mean)
namespace Continuum.AverageBalance

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D : Window E} (p : Problem D) {W T : Dom D →L[ℂ] Dom D}

variable {s : Finset ℕ} (U : ℕ → Dom D →L[ℂ] Dom D)

def first (s : Finset ℕ) := mean s (fun j => L p (U j))
def second (s : Finset ℕ) := mean s (fun j => R p (U j))

theorem balanced (s : Finset ℕ) :
    Balanced (direct p) (reverse p) (first p U s) (second p U s) :=
  BalancedPair.scale (BalancedPair.sum (L := fun i => L p (U i))
    (R := fun i => R p (U i)) s (fun _ _ => PatchComparison.balanced _ _)) _

theorem primary (h : s.Nonempty) (x : Dom D) :
    primaryOp p (first p U s) x = mean s (fun i => primaryOp p (L p (U i)) x) := by
  simp only [primaryOp,WaveComparison.primary,BalancedPair.out,first,mul_apply_eq_comp,
    sub_apply,_root_.smul_apply,FiniteAverage.apply]
  rw [← FiniteAverage.map,← FiniteAverage.map,FiniteAverage.sub,FiniteAverage.constant h,
    FiniteAverage.scale]

theorem secondary (h : s.Nonempty) (x : Dom D) :
    secondaryOp p (second p U s) x = mean s (fun i => secondaryOp p (R p (U i)) x) := by
  simp only [secondaryOp,WaveComparison.secondary,BalancedPair.back,second,mul_apply_eq_comp,
    sub_apply,_root_.smul_apply,FiniteAverage.apply]
  rw [← FiniteAverage.map,FiniteAverage.sub,FiniteAverage.constant h]

end Continuum.AverageBalance
