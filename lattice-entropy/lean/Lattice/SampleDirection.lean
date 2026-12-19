module

public import Lattice.SampleRemainder
public import Lattice.SectionCrossover
public import Lattice.FacetCrossover

/-!
# Boundary coefficients in a single normalization for curved and planar cuts
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise ContDiff Lattice.Symbol
open Lattice.Crystal Lattice.Rescale Lattice.ConvexSample
open Lattice.CropBox (Grid)
open Lattice.CropDrift (avgError mean abs_integrable constants)
open Lattice.Cooling (occupation valid)
open Lattice.Atoms (region)
open Lattice.LevelChart (lift Coordinates)
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Continuum.GraphWindow (Smooth Patch)
open Continuum.GraphWeights (Partition)
open Lattice.SampleEstimate
open Lattice.EntropySampling (Observable)
open Lattice.CropRemainder (q m)
open Lattice.SlabResponse (Regular)
open Lattice.SampleRemainder (residual Sections)
open Continuum.Directions (Sphere)
open Continuum.Dilation (loss)
open Continuum.FirstVariation (variation)
open scoped ENNReal
namespace Lattice.SampleDirection

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {bd : Bornology.IsBounded D}
    {L T a b c C B η δ β t₀ : ℝ} {Q R : Finset (Grid d) → ℝ} {P : Prop}
variable {g e : UnitAddTorus d → ℝ} {μ α : ℝ}
    {U : Finset (Patch (region D))} {f : ℝ → ℝ}
    {τ : Measure (Sphere (EuclideanSpace ℝ d))}

/-- Surface area on the spatial window is unscaled here. -/
def boundary (τ : Measure (Sphere (EuclideanSpace ℝ d))) (g : UnitAddTorus d → ℝ)
    (f : ℝ → ℝ) (T : ℝ) := ∫ y, WarmBoundary.directional (occupation g 0 T) f y ∂τ

def difference (τ : Measure (Sphere (EuclideanSpace ℝ d))) (g : UnitAddTorus d → ℝ)
    (α T : ℝ) :=
  boundary τ g (entropy α) T - weight α * boundary τ g LayerTransfer.variance T

def correction (D : Set (d → ℝ)) (a : Coordinates g) (L T : ℝ) :=
  Continuum.ThermalKernel.adjustment a.σ a.S (loss volume (region D))
    (variation volume (region D)) (L*T)

def variance (D : Set (d → ℝ)) (a : Coordinates g)
    (τ : Measure (Sphere (EuclideanSpace ℝ d))) (L T : ℝ) :=
  boundary τ g LayerTransfer.variance T + correction D a L T

def prediction (D : Set (d → ℝ)) (a : Coordinates g)
    (τ : Measure (Sphere (EuclideanSpace ℝ d))) (α L T : ℝ) :=
  boundary τ g (entropy α) T + weight α * correction D a L T

theorem moment (s : UnitAddTorus d → ℝ) (y : Sphere (EuclideanSpace ℝ d)) (t : ℝ) :
    WarmBoundary.density s LayerTransfer.variance y t =
      2⁻¹ * (LocalIncrement.increment s (t • (y:EuclideanSpace ℝ d))/(Real.pi*t^2)) := by
  rw [WarmBoundary.variance_density,WarmBilinear.density,LocalIncrement.increment]
  simp_rw [sq (s _-s _)]
  ring

theorem formula :
    boundary τ g LayerTransfer.variance T =
      Continuum.BoundaryMoment.integral ((2:ℝ≥0∞)⁻¹ • τ)
        (LocalIncrement.increment (occupation g 0 T)) := by
  simp only [boundary,WarmBoundary.directional,moment,integral_const_mul,
    Continuum.BoundaryMoment.integral,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]

theorem warm (D : Set (d → ℝ)) (a : Coordinates g) (h : 0 < T) :
    variance D a τ L T =
    WarmVariance.expression a.σ a.S D ((2:ℝ≥0∞)⁻¹ • τ) (FermiDirac.fermi g T) T L := by
  rw [variance,formula,CrossCriterion.occupancy h]
  rfl

theorem combined (D : Set (d → ℝ)) (a : Coordinates g) :
    difference τ g α T + weight α * variance D a τ L T = prediction D a τ α L T := by
  unfold difference variance prediction
  ring

#print axioms formula
#print axioms warm

end Lattice.SampleDirection
