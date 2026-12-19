module

public import Continuum.PhaseTiles

/-!
# A local geometric test for the averaged partition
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
namespace Continuum.TangentTiles

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D : Window E} {b : Scale} {p : ℕ → Problem D} {a : ℕ → E}
  {r : ℕ → ℝ}

def Accurate (U : Set E) (ν a : E) (r ε : ℝ) : Prop :=
  ∃ (s : ℝ) (W : Set E), MeasurableSet W ∧ volume W < ∞ ∧ volume.real W ≤ ε ∧
    ∀ ξ, ‖ξ‖ ≤ r → ξ ∉ W → (ξ+a ∈ U ↔ ⟪ν,ξ⟫_ℝ ≤ s)

def Covers (U : Set E) (r ε : ℝ) (g : Grid E) (T : ℕ → Tiles E) : Prop :=
  ∀ j a, good g j a → ∃ k ∈ (T j).S, closedBall a r ⊆ (T j).cell k ∧
    Accurate U ((T j).normal k) a r ε

theorem scheme {g : ℕ → Grid E} {T : ℕ → ℕ → Tiles E} {ε : ℕ → ℝ}
    (h : Control b p) (z : ∀ i, 0 < r i) (d : Rapid b (fun i => (r i)⁻¹))
    (w : Rapid b ε) (n : Many b g)
    (t : ∀ i, Covers (occupied (p i).Γ) (r i) (ε i) (g i) (T i)) :
    Scheme b p g (fun i j => PhaseTiles.apply (T i j) (p i)) := by
  refine ⟨n,fun _ _ _ => PhaseTiles.contract _ _,?_⟩
  intro j a good
  choose k e q s W m u bnd eqn using fun i => t i (j i) (a i) (good i)
  refine ⟨fun i => (T i (j i)).normal (k i),s,⟨fun i => (T i (j i)).nz _ (e i),?_⟩,
    PhaseTiles.packets (T := fun i => T i (j i)) h z d e q⟩
  refine ⟨r,W,z,d,m,u,w.of_le (Eventually.of_forall fun i => ?_),Eventually.of_forall eqn⟩
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact bnd i

def Geometric (Γ : Window E) : Prop :=
  ∀ {b : Scale} {ρ : ℕ → ℝ}, (∀ i, 1 ≤ ρ i) → Rapid b (fun i => (ρ i)⁻¹) →
    ∃ (g : ℕ → Grid E) (T : ℕ → ℕ → Tiles E) (r ε : ℕ → ℝ),
      (∀ i, 0 < r i) ∧ Rapid b (fun i => (r i)⁻¹) ∧ Rapid b ε ∧ Many b g ∧
      ∀ i, Covers (occupied (scale Γ (ρ i))) (r i) (ε i) (g i) (T i)

theorem supports {Γ : Window E} (h : Geometric Γ) : MixedPower.Supports Γ := by
  intro D b p ρ l m u f
  obtain ⟨g,T,r,ε,z,d,w,n,t⟩ := h m u
  refine ⟨g,_,scheme (T := T) l z d w n (fun i => ?_)⟩
  rw [f i]
  exact t i

end Continuum.TangentTiles
