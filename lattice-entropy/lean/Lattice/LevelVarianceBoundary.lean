module

public import Lattice.WarmBoundaryApprox
public import Lattice.WarmSmooth
public import Lattice.CrossVarianceGeometry

/-!
# Identifying the variance term of the warm boundary functional
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Topology Real UnitAddTorus
open scoped Classical Lattice.Symbol ContDiff ENNReal
open Continuum.Directions Continuum.GraphWindow Continuum.GraphWeights
open Lattice.Atoms Lattice.Symbol
namespace Lattice.LevelVariance

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {S : Finset (Patch (region D))}

/-- The two-point variance functional is the half-increment formula
with precisely the same angular normalization. -/
theorem density_eq (a : UnitAddTorus d → ℝ)
    (u : Sphere (EuclideanSpace ℝ d)) (t : ℝ) :
    WarmBoundary.density a LayerTransfer.variance u t =
      (LocalIncrement.increment a (t • (u : EuclideanSpace ℝ d))/(π*t^2))/2 := by
  unfold WarmBoundary.density LocalIncrement.increment
  simp_rw [WarmBoundary.U_variance]
  ring

theorem directional_eq (a : UnitAddTorus d → ℝ) (u : Sphere (EuclideanSpace ℝ d)) :
    WarmBoundary.directional a LayerTransfer.variance u =
      (∫ t : ℝ, LocalIncrement.increment a (t • (u : EuclideanSpace ℝ d))/(π*t^2))/2 := by
  unfold WarmBoundary.directional
  simp_rw [density_eq,integral_div]

/-- The matching half-area and variance normalization yields equality
of both boundary coefficients for every occupation. -/
theorem B_eq (a : UnitAddTorus d → ℝ) (A : Partition S) :
    WarmBoundary.B a LayerTransfer.variance A =
      Continuum.BoundaryMoment.integral (ColdVariance.halfArea A) (LocalIncrement.increment a) := by
  unfold WarmBoundary.B Continuum.BoundaryMoment.integral ColdVariance.halfArea
  simp_rw [directional_eq]
  rw [integral_div,integral_smul_measure,smul_eq_mul]
  norm_num
  ring

end Lattice.LevelVariance
