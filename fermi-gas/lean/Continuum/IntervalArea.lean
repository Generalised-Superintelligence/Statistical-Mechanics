module

public import Continuum.BallCalibration

/-!
# The second entropy coefficient for arbitrary pairs of smooth windows
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory Function
open scoped Classical InnerProductSpace ENNReal Pointwise BigOperators ComplexConjugate
open Continuum.Band (Window Dom data finite)
open Continuum.ScaledMixed (scale)
open Continuum.SectionCoordinates (Plane split preserves)
open Continuum.Cylinder (product interval base)
open Continuum.RoundWindow (reference)
open Continuum.BallChord (band radius)
open Continuum.IntervalExcess (line)
open Continuum.UniversalExcess (scalar)
open Continuum.CountKernel (unitMass)
open Continuum.PowerEnvelope (moment)
open Continuum.TraceExcess (weight value)
open Continuum.VarianceResolvent (variance)
open Continuum.Renyi (entropy)
open Continuum.FibreMoment (mass)
open Continuum.ExcessApproximation (evaluate balanced)
open Continuum.UnitShell (tile)
open Continuum.PolynomialFibre (cell total sample)
open Continuum.ChordAverage (mean TangentialLimit)
open Continuum.GraphWindow (Smooth Patch)
open Continuum.GraphWeights (Partition)
open Continuum.ProjectedArea (half)
open Continuum.CauchyPair (slope)
namespace Continuum.IntervalArea

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D Γ : Window E} {α : ℝ} {n : ℕ}
variable {S : Finset (Patch D.region)} {T : Finset (Patch Γ.region)}

theorem normalization (p : 0 < α) (d : Module.finrank ℝ E = n+1) :
    scalar E α n = ((2*Real.pi)^n)⁻¹ * IntervalExcess.constant α := by
  let b := (stdOrthonormalBasis ℝ E).reindex (finCongr d)
  simpa [unitMass,Plane] using BallCalibration.scalar_eq b p

variable (a : Partition S) (b : Partition T)

theorem coefficient (p : 0 < α) (s : Smooth D.region) (h : Smooth Γ.region)
    (d : Module.finrank ℝ E = n+1) :
    ExcessLimit.coefficient α D Γ n =
      ((2*Real.pi)^n)⁻¹ * IntervalExcess.constant α * slope (half a) (half b) := by
  rw [UniversalExcess.rigidity a b p s h d,normalization p d]

theorem expansion (p : 0 < α) (s : Smooth D.region) (h : Smooth Γ.region)
    (d : Module.finrank ℝ E = n+1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      |Band.trace (scale D L) Γ (entropy α) / L^n -
       (EntropyArea.leading a b α * Real.log L +
        (weight α * VarianceArea.coefficient D.region Γ.region (half a) (half b) +
         ((2*Real.pi)^n)⁻¹ * IntervalExcess.constant α * slope (half a) (half b)))| ≤ C * L^(-ε) := by
  simpa only [normalization p d] using UniversalExcess.expansion a b p s h d

end Continuum.IntervalArea
