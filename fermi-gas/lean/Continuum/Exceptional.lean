module

public import Continuum.AverageBalance

/-!
# From translated patch tests to all plane waves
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
namespace Continuum.Exceptional

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D : Window E} {b : Scale} {p : ℕ → Problem D} {a ν : ℕ → E} {s : ℕ → ℝ}

structure Grid (E : Type u) where
  shifts : Finset ℕ
  bad : E → Finset ℕ
  count : ℕ
  bound : ∀ x, (bad x).card ≤ count
  many : count < shifts.card

variable {g : ℕ → Grid E}

def good (g : Grid E) (j : ℕ) (a : E) := j ∈ g.shifts ∧ j ∉ g.bad a

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
theorem nonempty (g : Grid E) : g.shifts.Nonempty :=
  Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) g.many)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
theorem exists_good (g : Grid E) (a : E) : ∃ j, good g j a := by
  by_contra! e
  have h : g.shifts ⊆ g.bad a := fun i l => by_contra fun k => e i ⟨l,k⟩
  exact g.many.not_ge ((Finset.card_le_card h).trans (g.bound a))

structure Many (b : Scale) (g : ℕ → Grid E) : Prop where
  small : Rapid b (fun i => ((g i).shifts.card:ℝ)⁻¹)
  count : Poly b (fun i => ((g i).count:ℝ))

theorem average (d : Many b g) {P : ℕ → Dom D →L[ℂ] Dom D}
    {F : ℕ → ℕ → Dom D →L[ℂ] Dom D} {B : ℕ → ℝ}
    (k : Poly b B) (v : ∀ i j, j ∈ (g i).shifts → ‖F i j‖ ≤ B i)
    (e : ∀ i x, P i x = mean (g i).shifts (fun j => F i j x))
    (test : ∀ (l : ℕ → ℕ) (a : ℕ → E), (∀ i, good (g i) (l i) (a i)) →
      Rapid b (fun i => F i (l i) (frame D (a i) (PacketFrame.origin D)))) :
    ∃ r : ℕ → ℝ, Rapid b r ∧ ∀ i, Small (P i) (r i) := by
  let S (i : ℕ) := {z : ℕ × E | good (g i) z.1 (frequency z.2)}
  have h (i : ℕ) : (S i).Nonempty := by
    obtain ⟨j,l⟩ := exists_good (g i) (frequency 0)
    exact ⟨(j,0),l⟩
  let H (i : ℕ) (z : ℕ × E) := F i z.1 (plane D z.2)
  let C (i : ℕ) := B i * PlaneRows.radius D
  have c : Poly b C := k.mul (Rates.Poly.constant _ _)
  have y (i j : ℕ) (u : j ∈ (g i).shifts) : Small (F i j) (C i) := PacketCost.evaluate (v _ _ u)
  have a (i : ℕ) (z : ℕ × E) (u : z ∈ S i) : ‖H i z‖ ≤ C i := y i _ u.1 _
  have t (z : ℕ → ℕ × E) (u : ∀ i, z i ∈ S i) : Rapid b (fun i => H i (z i)) := by
    have o := test (fun i => (z i).1) (fun i => frequency (z i).2) u
    simp only [PacketFrame.wave] at o
    exact o
  obtain ⟨r,j,w,l⟩ := UniformPacket.uniform S h H C a t
  refine ⟨_,j.add (d.small.mul (d.count.mul c)),fun i x => ?_⟩
  have u := nonempty (g i)
  obtain ⟨j₀,p₀⟩ := nonempty (g i)
  have m := PacketBound.nonneg (y i _ p₀)
  rw [e]
  refine (FiniteAverage.cost (bad := (g i).bad (frequency x)) u (w i) m
    (fun j r q => l i (j,x) ⟨r,q⟩) (fun j q => y i j q x)).trans ?_
  gcongr
  exact (g i).bound _

end Continuum.Exceptional
