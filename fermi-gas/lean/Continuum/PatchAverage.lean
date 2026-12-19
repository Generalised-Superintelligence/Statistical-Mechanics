module

public import Continuum.Exceptional

/-!
# A uniform response estimate from a family of shifted patches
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
namespace Continuum.PatchAverage

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D : Window E} {b : Scale} {p : ℕ → Problem D} {a ν : ℕ → E} {s : ℕ → ℝ}

variable {U : ℕ → Dom D →L[ℂ] Dom D}

variable {g : ℕ → Grid E} {W : ℕ → ℕ → Dom D →L[ℂ] Dom D}

structure Scheme (b : Scale) (p : ℕ → Problem D) (g : ℕ → Grid E)
    (W : ℕ → ℕ → Dom D →L[ℂ] Dom D) : Prop where
  many : Many b g
  contract : ∀ i j, j ∈ (g i).shifts → ‖W i j‖ ≤ 1
  fit : ∀ (j : ℕ → ℕ) (a : ℕ → E), (∀ i, good (g i) (j i) (a i)) →
    ∃ ν s, Fit b p a ν s ∧ Matches b p a ν (fun i => W i (j i))

theorem bound (h : Control b p) (m : Scheme b p g W) :
    ∃ e : ℕ → ℝ, Rapid b e ∧ ∀ i, Target (p i) (e i) := by
  have q : Poly b (fun i => PacketCost.side (p i)) :=
    (Rates.Poly.constant b (1:ℝ)).add (h.price.mul (h.price.mul (Rates.Poly.constant b 3)))
  have l : Poly b (fun i => PacketCost.top (p i)) := (q.mul (h.price.add h.price)).mul q
  have r : Poly b (fun i => PacketCost.bottom (p i)) := h.price.add h.price
  obtain ⟨u,f,x⟩ := Exceptional.average m.many
    (P := fun i => primaryOp (p i) (AverageBalance.first (p i) (W i) (g i).shifts))
    (F := fun i j => primaryOp (p i) (L (p i) (W i j))) l
    (fun i j d => PacketCost.top_bound _ (PacketCost.first _ (m.contract i j d)))
    (fun i => AverageBalance.primary _ _ (Exceptional.nonempty _))
    (by
      intro j a o
      obtain ⟨ν,s,k,t⟩ := m.fit j a o
      exact PatchComparison.primary_error h k t)
  obtain ⟨v,k,y⟩ := Exceptional.average m.many
    (P := fun i => secondaryOp (p i) (AverageBalance.second (p i) (W i) (g i).shifts))
    (F := fun i j => secondaryOp (p i) (R (p i) (W i j))) r
    (fun i j d => PacketCost.bottom_bound _ (PacketCost.second _ (m.contract i j d)))
    (fun i => AverageBalance.secondary _ _ (Exceptional.nonempty _))
    (by
      intro j a o
      obtain ⟨ν,s,k,t⟩ := m.fit j a o
      exact PatchComparison.secondary_error h k t)
  exact ⟨_,f.add (k.left h.coefficient.norm),fun i => ⟨_,_,_,_,
    AverageBalance.balanced (p i) (W i) (g i).shifts,x i,y i,le_rfl⟩⟩

end Continuum.PatchAverage
