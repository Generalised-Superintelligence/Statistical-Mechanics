module

public import Continuum.BallPartition

/-!
# From a uniform local estimate to the operator approximation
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
open Continuum.BallPartition (Local)
namespace Continuum.PatchGeometry

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {U : Set E} {r L ε : ℝ} {m N : ℕ} {S : Finset E}

def Overlap (E : Type u) [NormedAddCommGroup E] (m : ℕ) : Prop :=
  ∀ {L : ℝ} {S : Finset E}, 0 < L → LocalPacking.Apart L S →
    ∀ a, (S.filter (fun x => dist a x ≤ 3*L)).card ≤ m

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem bounded (Γ : Window E) : Bornology.IsBounded (occupied Γ) := by
  refine (Γ.bounded.smul₀ (-(2*Real.pi))⁻¹).subset fun a h => ?_
  exact ⟨angular a,h,WholeSpace.cancel' a⟩

theorem one_scale (h : Overlap E m) (p : 0 < r) (t : m < N)
    (l : 4*(N:ℝ)*r ≤ L) (w : Local U L r ε) (v : 0 ≤ ε)
    (z : Bornology.IsBounded U) :
    ∃ (g : Grid E) (T : ℕ → Tiles E),
      g.count = m ∧ g.shifts.card = N ∧ Covers U r ε g T := by
  have n : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt t
  have y : 0 < L := lt_of_lt_of_le (by positivity) l
  obtain ⟨A,k,i⟩ := LocalPacking.net z y
  let d : Parameters A L r m N := ⟨p,t,l,h y k⟩
  obtain ⟨T,q⟩ := BallPartition.covers d i w v
  exact ⟨grid d,T,rfl,Finset.card_range _,q⟩

def AtScale (Γ : Window E) (m : ℕ) (ρ r ε : ℝ) (N : ℕ) : Prop :=
  0 < r ∧ 0 ≤ ε ∧ m < N ∧ r ≤ (N:ℝ) ∧ Local (occupied (scale Γ ρ)) (4*(N:ℝ)*r) r ε

theorem assemble {Γ : Window E} (h : Overlap E m)
    (k : ∀ {b : Scale} {ρ : ℕ → ℝ}, (∀ i, 1 ≤ ρ i) → Rapid b (fun i => (ρ i)⁻¹) →
      ∃ (r ε : ℕ → ℝ) (N : ℕ → ℕ), Rapid b (fun i => (r i)⁻¹) ∧ Rapid b ε ∧
        ∀ i, AtScale Γ m (ρ i) (r i) (ε i) (N i)) :
    Geometric Γ := by
  intro b ρ z t
  obtain ⟨a,u,n,d,w,q⟩ := k z t
  choose g T c e j using fun i => one_scale h (q i).1 (q i).2.2.1 le_rfl (q i).2.2.2.2
    (q i).2.1 (bounded _)
  refine ⟨g,T,a,u,fun i => (q i).1,d,w,⟨d.of_le (Eventually.of_forall fun i => ?_),
    (Rates.Poly.constant b (m:ℝ)).le (Eventually.of_forall fun i => ?_)⟩,j⟩
  · rw [e,Real.norm_of_nonneg (by positivity)]
    simpa only [one_div] using one_div_le_one_div_of_le (q i).1 (q i).2.2.2.1
  rw [c]

end Continuum.PatchGeometry
