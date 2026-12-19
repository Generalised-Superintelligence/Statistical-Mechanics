module

public import Continuum.PacketCost

/-!
# A uniform estimate from a test on arbitrary sequences of good packets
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
namespace Continuum.UniformPacket

variable {F : Type*} [NormedAddCommGroup F]

theorem select {I : Type*} (s : Set I) (h : s.Nonempty)
    (f : I → F) (B : ℝ) (v : ∀ i ∈ s, ‖f i‖ ≤ B) :
    ∃ i ∈ s, ∀ j ∈ s, ‖f j‖ ≤ 2*‖f i‖ := by
  let V := (fun i => ‖f i‖) '' s
  have t : BddAbove V := ⟨B,by
    rintro _ ⟨i,a,rfl⟩
    exact v i a⟩
  have j (i : I) (a : i ∈ s) : ‖f i‖ ≤ sSup V := le_csSup t ⟨i,a,rfl⟩
  by_cases d : 0 < sSup V
  · obtain ⟨_,⟨i,a,rfl⟩,p⟩ := exists_lt_of_lt_csSup (h.image _) (half_lt_self d)
    refine ⟨i,a,fun u m => (j u m).trans ?_⟩
    linarith
  obtain ⟨i,a⟩ := h
  exact ⟨i,a,fun u m => (j u m).trans ((le_of_not_gt d).trans (by positivity))⟩

theorem uniform {I : ℕ → Type*} {b : Scale} (s : ∀ i, Set (I i))
    (h : ∀ i, (s i).Nonempty) (f : ∀ i, I i → F) (B : ℕ → ℝ)
    (v : ∀ i j, j ∈ s i → ‖f i j‖ ≤ B i)
    (test : ∀ z : ∀ i, I i, (∀ i, z i ∈ s i) → Rapid b (fun i => f i (z i))) :
    ∃ e : ℕ → ℝ, Rapid b e ∧ (∀ i, 0 ≤ e i) ∧ ∀ i j, j ∈ s i → ‖f i j‖ ≤ e i := by
  choose z d w using (fun i => select (s i) (h i) (f i) (B i) (v i))
  exact ⟨_,(test z d).norm.left (Rates.Poly.constant b 2),fun _ => by positivity,w⟩

end Continuum.UniformPacket
