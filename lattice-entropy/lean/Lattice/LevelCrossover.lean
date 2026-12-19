module

public import Lattice.LevelChart
public import Lattice.CrossVariance

/-!
# Thermal variance without a parametrization hypothesis
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology UnitAddTorus
open scoped Classical Pointwise ContDiff
open Lattice.Crystal
open Lattice.LevelBand
open scoped ENNReal RealInnerProductSpace
open Lattice.Sampling Lattice.Symbol Lattice.Surface Lattice.LevelChart
open Lattice.Rescale Lattice.ConvexSample Lattice.Atoms
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Lattice.ColdVariance (halfArea)
open Lattice.FermiDirac (fermi)
namespace Lattice.LevelCrossover

variable {d : Type*} [Fintype d] [Nonempty d] {D : Set (d → ℝ)}
    {P : Finset (Patch (region D))} {g : UnitAddTorus d → ℝ}

def prediction (A : Partition P) (a : Coordinates g) (T R : ℝ) :=
  WarmVariance.expression a.σ a.S D (halfArea A) (fermi g T) T R

/-- One coordinate system works at every positive temperature and
for every smooth spatial window, including disconnected or nonconvex cuts. -/
theorem regular (hf : ContDiff ℝ ∞ (g ∘ Angular.wrap))
    (reg : ∀ x, g (Angular.wrap x) = 0 → fderiv ℝ (g ∘ Angular.wrap) x ≠ 0) :
    ∃ a : Coordinates g, ∀ {D : Set (d → ℝ)} {P : Finset (Patch (region D))}
      (A : Partition P), IsOpen D → ∀ bnd : Bornology.IsBounded D,
      D.Nonempty → Smooth (region D) →
    ∃ C B H : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ 0 ≤ H ∧
      ∀ R : ℝ, 1 ≤ R → ∀ T : ℝ, 0 < T →
      |areaInv d R * Surface.average (fermi g T) (sites bnd R) -
        prediction A a T R| ≤ C/R^(1/3:ℝ) ∧
      (∫ θ in unitCell, |areaInv d R * excess (fermi g T) (sites bnd R θ) -
        prediction A a T R|) ≤ B/R^(1/4:ℝ) ∧
      ∀ θ ∈ unitCell, |areaInv d R * excess (fermi g T) (sites bnd R θ) -
        prediction A a T R| ≤ H := by
  obtain ⟨a⟩ := exists_coordinates hf reg
  refine ⟨a,fun A op bd ne sm => ?_⟩
  exact CrossVariance.crossover a.σ a.S A op bd ne sm a.haarChart a.lower

#print axioms regular

end Lattice.LevelCrossover
