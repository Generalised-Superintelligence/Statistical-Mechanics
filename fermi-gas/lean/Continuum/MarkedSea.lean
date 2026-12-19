module

public import Continuum.FullPotential

/-!
# A Fermi sea with two marked regions and one background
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
namespace Continuum.MarkedSea

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Z Γ : Window E} {z u v : ℝ}

structure Problem (D : Window E) where
  X : Window E
  Y : Window E
  Z : Window E
  Γ : Window E
  z : ℝ
  u : ℝ
  v : ℝ
  cuts : Cuts D X Y Z
  positive : -1 < z
  first : u ∈ unit
  second : v ∈ unit

variable (p : Problem D)

def Bounded (M : ℝ) : Prop := Variation p.X M ∧ Variation p.Y M ∧ Variation p.Z M

def cost := price p.z

def gain := factor p.z p.u p.v

def base := projection D p.Γ
def actual := deformed D p.X p.Y p.Z p.Γ p.z p.u p.v
def localWeight := potential D p.X p.Y p.Z p.z p.u p.v
def globalWeight := operator p.X p.Y p.Z p.z p.u p.v
def logField := logarithm p.X p.Y p.Z p.z p.u p.v

def direct := forward D p.X p.Y (base p)
def reverse := forward D p.Y p.X (actual p)

def primaryOp (L : Dom D →L[ℂ] Dom D) := primary D p.X p.Y p.Z p.Γ p.z p.u p.v L
def secondaryOp (R : Dom D →L[ℂ] Dom D) := secondary D p.X p.Y p.Γ p.z p.u p.v R

def Target (e : ℝ) := PlaneCriterion.Approximation D p.X p.Y p.Z p.Γ p.z p.u p.v e

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem unit_cost : 1 ≤ cost p := LogResolvent.unit p.positive

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem price_pos : 0 < cost p := zero_lt_one.trans_le (unit_cost p)

theorem base_norm : ‖base p‖ ≤ 1 := PacketFrame.projection_bound D p.Γ

theorem actual_norm : ‖actual p‖ ≤ cost p :=
  ResponseNorm.bound p.cuts p.Γ p.positive p.first p.second

theorem local_norm : ‖localWeight p‖ ≤ cost p * 3 :=
  ResponseNorm.weight _ _ _ _ p.positive p.first p.second

theorem global_norm : ‖globalWeight p‖ ≤ cost p :=
  FullPotential.bound p.cuts p.positive p.first p.second

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem gain_norm : ‖gain p‖ ≤ cost p :=
  WavePrice.norm p.positive p.first p.second

theorem direct_norm : ‖direct p‖ ≤ 1 :=
  (ResponseNorm.sandwich _ _ _ _).trans (base_norm p)

theorem reverse_norm : ‖reverse p‖ ≤ cost p :=
  (ResponseNorm.sandwich _ _ _ _).trans (actual_norm p)

theorem solve : Solves (base p) (actual p) (localWeight p) :=
  WaveResponse.solves _ p.cuts p.positive p.first p.second

theorem log_bound : Data (logField p) (Real.log (cost p)) :=
  WindowLog.data p.cuts p.positive p.first p.second

theorem acts : Acts (1+globalWeight p) (ExponentialLimit.field (logField p)) :=
  FullPotential.exponential p.cuts p.positive p.first p.second

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem x_inside : p.X.region ⊆ D.region := fun _ h => p.cuts.inside (Or.inl (Or.inl h))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem y_inside : p.Y.region ⊆ D.region := fun _ h => p.cuts.inside (Or.inl (Or.inr h))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem z_inside : p.Z.region ⊆ D.region := fun _ h => p.cuts.inside (Or.inr h)

theorem monotone : Monotone (Target p) := by
  rintro r s h ⟨L,R,l,o,a,b,c,d⟩
  exact ⟨L,R,l,o,a,b,c,d.trans h⟩

end Continuum.MarkedSea
