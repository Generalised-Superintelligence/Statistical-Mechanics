module

public import Continuum.FrequencyBlocks
public import Continuum.MixedPower

/-!
# Approximation of a modulated packet by its containing cell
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
namespace Continuum.PacketCells

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D : Window E} {b : Scale} {p : ℕ → Problem D} {a : ℕ → E}
  {r : ℕ → ℝ}

theorem tail {C : ℕ → Set E} {f : ℕ → Full E} (h : Regular b f)
    (m : ∀ i, MeasurableSet (C i)) (z : ∀ i, 0 < r i)
    (d : Rapid b (fun i => (r i)⁻¹)) (k : ∀ i, closedBall (a i) (r i) ⊆ C i) :
    Rapid b (fun i => modulate (a i) (f i) - band (C i) (modulate (a i) (f i))) := by
  have u : BandError.Close b (fun _ => (univ : Set E)) (fun i => moved (C i) (a i)) := by
    refine ⟨r,fun _ => ∅,z,d,fun _ => MeasurableSet.empty,by simp,?_,?_⟩
    · simpa only [measureReal_empty] using (Rates.Rapid.zero (E := ℝ) b)
    exact Eventually.of_forall fun i ξ q _ => iff_of_true (mem_univ _) (k i
      (by simp only [mem_closedBall,dist_eq_norm,add_sub_cancel_right,q]))
  refine (BandError.rapid h (fun _ => MeasurableSet.univ)
    (fun i => FrequencyCut.measurable (m i) _) u).le (Eventually.of_forall fun i => ?_)
  have e : InBand univ (f i) :=
    Eventually.of_forall fun x t => (t (mem_univ _)).elim
  rw [FrequencyCut.conjugate (m i),← map_sub,WholeSpace.norm_modulate,
    BandSupport.fixed MeasurableSet.univ e]

variable {I : ℕ → Type u} {S : ∀ i, Finset (I i)} {C : ∀ i, I i → Set E}
  {A : ∀ i, I i → Full E →L[ℂ] Full E} {k : ∀ i, I i}

theorem represents (l : ∀ i, Cells (S i) (C i))
    (w : ∀ i j, j ∈ S i → ‖A i j‖ ≤ 1)
    (e : ∀ i, k i ∈ S i) (g : Spatial b (fun i => A i (k i)))
    (o : Spatial b (fun _ => cut D.region))
    (z : ∀ i, 0 < r i) (d : Rapid b (fun i => (r i)⁻¹))
    (q : ∀ i, closedBall (a i) (r i) ⊆ C i (k i)) :
    Models b (test D a) (fun i => compress D (block (S i) (C i) (A i))) (fun i => A i (k i)) := by
  obtain ⟨c,u,_,_,m⟩ := g.representation
  refine FrameModel.multiplier D m g ((Rates.Poly.constant b (1:ℝ)).of_le
    (Eventually.of_forall fun i => FrequencyBlocks.contract (l i) (w i))) o ?_
  intro f h
  have t (i : ℕ) := (l i).measurable _ (e i)
  have x := (tail h t z d q).norm
  have y := (tail (h.spatial g) t z d q).norm
  refine ((x.add x).add y).of_le (Eventually.of_forall fun i => ?_)
  have fwd : modulate (a i) (A i (k i) (f i)) = A i (k i) (modulate (a i) (f i)) :=
    DFunLike.congr_fun (BoundedMultiplier.commute (WholeSpace.acts (a i)) (m i)) (f i)
  simp only [fwd]
  exact FrequencyBlocks.compare (l i) (w i) (e i) _

end Continuum.PacketCells
