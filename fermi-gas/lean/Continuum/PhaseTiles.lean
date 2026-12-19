module

public import Continuum.PacketCells

/-!
# One contraction for all packets in a frequency partition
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
open Continuum.Exceptional (Grid Many good)
open Continuum.PatchAverage (Scheme)
open Continuum.UniformMixed (Gap)
open Continuum.ScaledMixed (scale)
open Continuum.VarianceResolvent (variance)
open Continuum.FrequencyBlocks (Cells block)
namespace Continuum.PhaseTiles

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D : Window E} {b : Scale} {p : ℕ → Problem D} {a : ℕ → E}
  {r : ℕ → ℝ}

structure Tiles (E : Type u) [NormedAddCommGroup E] [MeasurableSpace E] where
  I : Type u
  S : Finset I
  cell : I → Set E
  cells : Cells S cell
  normal : I → E
  nz : ∀ i ∈ S, normal i ≠ 0

def apply (T : Tiles E) (p : Problem D) :=
  compress D (block T.S T.cell (fun j => turn p (T.normal j)))

theorem unit (p : Problem D) (v : E) : ‖turn p v‖ ≤ 1 :=
  BoundedMultiplier.estimate (FlatPhase.bounded v (logField p))

theorem contract (T : Tiles E) (p : Problem D) : ‖apply T p‖ ≤ 1 :=
  (FrameModel.size D _).trans (FrequencyBlocks.contract T.cells (fun _ _ => unit p _))

variable {T : ℕ → Tiles E} {k : ∀ i, (T i).I}

theorem packets (h : Control b p) (z : ∀ i, 0 < r i) (d : Rapid b (fun i => (r i)⁻¹))
    (e : ∀ i, k i ∈ (T i).S) (q : ∀ i, closedBall (a i) (r i) ⊆ (T i).cell (k i)) :
    Matches b p a (fun i => (T i).normal (k i)) (fun i => apply (T i) (p i)) := by
  have u := PhaseFamily.unitary h.logarithm (fun i => (T i).normal (k i))
  have l (i) := (T i).cells
  constructor
  · exact PacketCells.represents l (A := fun i j => turn (p i) ((T i).normal j))
      (fun _ _ _ => unit _ _) e u.1 h.frame z d q
  simp only [apply,FrameModel.adj,fun i => FrequencyBlocks.adj (l i)]
  exact PacketCells.represents l (A := fun i j => adjoint (turn (p i) ((T i).normal j)))
    (fun _ _ _ => (adjoint.norm_map _).le.trans (unit _ _)) e u.2 h.frame z d q

end Continuum.PhaseTiles
