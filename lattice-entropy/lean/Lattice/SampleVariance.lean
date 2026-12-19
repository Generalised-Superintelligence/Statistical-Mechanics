module

public import Lattice.SampleDirection

/-!
# Variance estimates on the same space of samples as the entropy remainder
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
open Lattice.SampleDirection (difference prediction variance)
namespace Lattice.SampleVariance

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {bd : Bornology.IsBounded D}
    {L T a b c C B η δ β t₀ : ℝ} {Q R : Finset (Grid d) → ℝ} {P : Prop}
variable {g e : UnitAddTorus d → ℝ} {μ α : ℝ}
    {U : Finset (Patch (region D))} {f : ℝ → ℝ}
    {τ : Measure (Sphere (EuclideanSpace ℝ d))}

def Hot (bd : Bornology.IsBounded D) (P : Prop)
    (a : Coordinates g) (τ : Measure (Sphere (EuclideanSpace ℝ d))) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ T : ℝ, 0 < T → ∀ L : ℝ, 1 ≤ L →
    Error bd P (Surface.excess (occupation g 0 T)) L (variance D a τ L T) (C/L^δ)

variable [Nonempty d]

theorem smooth (a : Coordinates g) (A : Partition U) (op : IsOpen D)
    (bd : Bornology.IsBounded D) (ne : D.Nonempty) (sm : Smooth (region D)) :
    Hot bd (Sections D) a (Continuum.GraphArea.area A) := by
  by_cases w : Sections D
  · obtain ⟨N,h⟩ := w
    obtain ⟨_,C,_,c,k⟩ := SectionCrossover.thermal_variance a.σ a.S A op bd ne sm h
      a.haarChart a.lower
    refine ⟨1/4,C,by norm_num,c,?_⟩
    intro T ht L hl
    rw [SampleDirection.warm D a ht,CrossCriterion.occupancy ht]
    exact of_all op hl (k L hl T ht).2
  · obtain ⟨_,C,_,_,c,_,k⟩ := CrossVariance.crossover a.σ a.S A op bd ne sm a.haarChart a.lower
    refine ⟨1/4,C,by norm_num,c,?_⟩
    intro T ht L hl
    rw [SampleDirection.warm D a ht,CrossCriterion.occupancy ht]
    exact ⟨(k L hl T ht).2.1,fun h => (w h).elim⟩

theorem poly (a : Coordinates g) (A : CrossPoly.Cover (region D)) (op : IsOpen D)
    (bd : Bornology.IsBounded D) (ne : D.Nonempty)
    (ro : interior (closure (region D)) = region D) :
    Hot bd True a (CrossPoly.area A) := by
  obtain ⟨_,C,_,c,k⟩ := CrossPoly.thermal_variance a.σ a.S A op bd ne ro a.haarChart a.lower
  refine ⟨1/5,C,by norm_num,c,?_⟩
  intro T ht L hl
  rw [SampleDirection.warm D a ht,CrossCriterion.occupancy ht]
  exact of_all op hl (k L hl T ht).2

#print axioms smooth
#print axioms poly

end Lattice.SampleVariance
