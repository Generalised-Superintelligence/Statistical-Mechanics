module

public import Continuum.ShiftedRadii
public import Continuum.TangentTiles

/-!
# Assembly of the geometric criterion from tangent half-spaces on balls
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
open Continuum.PhaseTiles (Tiles)
open Continuum.TangentTiles (Accurate Covers Geometric)
open Continuum.ShiftedRadii (radius grid Parameters)
namespace Continuum.BallPartition

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {U : Set E} {r L ε : ℝ} {m N : ℕ} {S : Finset E}

def Local (U : Set E) (L r ε : ℝ) : Prop :=
  ∀ x, ∃ ν : E, ‖ν‖ = 1 ∧ ∀ a, closedBall a r ⊆ closedBall x (2*L) →
    Accurate U ν a r ε

theorem outside {a ν : E} (p : ‖ν‖ = 1) (q : 0 ≤ ε)
    (h : ∀ y ∈ closedBall a r, y ∉ U) : Accurate U ν a r ε := by
  refine ⟨-r-1,∅,MeasurableSet.empty,by simp,by simpa,?_⟩
  intro ξ t _
  have k := h (ξ+a) (by simp only [mem_closedBall,dist_eq_norm,add_sub_cancel_right,t])
  have u := abs_real_inner_le_norm ν ξ
  rw [p,one_mul] at u
  exact iff_of_false k (by linarith [(abs_le.mp u).1])

def partition (S : Finset E) (ν : Option E → E) (v : ∀ x, ‖ν x‖ = 1)
    (L r : ℝ) (j : ℕ) : Tiles E where
  I := Option E
  S := Finset.insertNone S
  cell := RadialCells.cell S (radius L r j)
  cells := RadialCells.cells _ _
  normal := ν
  nz x _ := norm_ne_zero_iff.mp ((v x) ▸ one_ne_zero)

theorem covers (d : Parameters S L r m N) (u : ∀ y ∈ U, ∃ x ∈ S, dist y x ≤ L)
    (l : Local U L r ε) (q : 0 ≤ ε) : ∃ T, Covers U r ε (grid d) T := by
  choose ν v t using l
  let T := partition S (fun x => ν (x.getD 0)) (fun _ => v _) L r
  refine ⟨T,?_⟩
  intro j a h
  obtain ⟨k,i,g⟩ := ShiftedRadii.good_cell d h
  refine ⟨k,i,g,?_⟩
  have w := d.range (j := j) h.1
  cases k with
  | none =>
    apply outside (v 0) q
    intro y b p
    obtain ⟨x,z,e⟩ := u y p
    exact ((RadialCells.outside.mp (g b)) x z).not_ge (e.trans w.1)
  | some x =>
    apply t x
    exact fun _ e => mem_closedBall.mpr ((RadialCells.inside.mp (g e)).1.trans w.2)

end Continuum.BallPartition
