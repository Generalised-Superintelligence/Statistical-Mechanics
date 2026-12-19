module

public import Lattice.CoolEndpoint

/-!
# The common geometric prediction for variance down to temperature zero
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
open Lattice.Symbol (Occupation coeff hermitian)
open Lattice.FlowRelative (distance coeff_bound distance_nonneg)
open Lattice.CoolLimit (Match)
open Lattice.SampleRemainder (Warm)
open Lattice.CoolEndpoint (Endpoint)
open Continuum.GeometricExpansion (leading)
namespace Lattice.CoolVariance

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {bd : Bornology.IsBounded D}
    {L T a b c C B η δ β t₀ : ℝ} {Q R : Finset (Grid d) → ℝ} {P : Prop}
variable {g e : UnitAddTorus d → ℝ} {μ α : ℝ}
    {U : Finset (Patch (region D))} {f : ℝ → ℝ}
    {τ : Measure (Sphere (EuclideanSpace ℝ d))}
variable {s t : UnitAddTorus d → ℝ}
    {mg : Measurable g} {hα : 0 < α} {p n K : ℝ}
variable {x : Coordinates g}

def atZero (D : Set (d → ℝ)) (x : Coordinates g)
    (τ : Measure (Sphere (EuclideanSpace ℝ d))) (L : ℝ) :=
  leading (LevelCold.normals x.σ x.S) ((2:ℝ≥0∞)⁻¹ • τ) * Real.log L +
    VarianceArea.coefficient D (LevelCold.seaSet g) ((2:ℝ≥0∞)⁻¹ • τ) (LevelCold.normals x.σ x.S)

def profile (D : Set (d → ℝ)) (x : Coordinates g)
    (τ : Measure (Sphere (EuclideanSpace ℝ d))) (L T : ℝ) :=
  if T = 0 then atZero D x τ L
  else atZero D x τ L - CrossPsi.psi x.σ x.S (loss volume (region D)) (L*T)

structure Control (bd : Bornology.IsBounded D) (P : Prop) (x : Coordinates g)
    (τ : Measure (Sphere (EuclideanSpace ℝ d))) (t₀ : ℝ) : Prop where
  cold : ∃ β C : ℝ, 0 < β ∧ 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
    Error bd P (Surface.excess (occupation g 0 0)) L (atZero D x τ L) (C/L^β)
  thermal : ∃ K ≥ 0, ∀ L ≥ 1, ∀ T ∈ Ioc (0:ℝ) t₀,
    |variance D x τ L T-profile D x τ L T| ≤ K*T^(1/4:ℝ)

variable [Nonempty d]

theorem smooth (x : Coordinates g) (A : Partition U) (op : IsOpen D) (bd : Bornology.IsBounded D)
    (ne : D.Nonempty) (sm : Smooth (region D)) (t₀ : ℝ) :
    Control bd (Sections D) x (Continuum.GraphArea.area A) t₀ := by
  constructor
  · rw [CrossCriterion.zero]
    by_cases w : Sections D
    · obtain ⟨N,h⟩ := w
      obtain ⟨_,B,_,hB,v⟩ := SectionCrossover.zero_crossover x.σ x.S A op bd sm h
        x.haarChart x.lower
      exact ⟨1/4,B,by norm_num,hB,fun L hl => of_all op hl (v L hl).2⟩
    · obtain ⟨C,_,hC,_,v⟩ := CrossUniversal.zero_crossover x.σ x.S A op bd sm x.haarChart x.lower
      exact ⟨1/4,C,by norm_num,hC,fun L hl => ⟨(v L hl).2.1,fun z => (w z).elim⟩⟩
  · obtain ⟨K,hK,j⟩ := CrossUniversal.expression_bound x.σ x.S A op bd ne sm
      x.haarChart x.lower t₀
    refine ⟨K,hK,?_⟩
    intro L hl T ht
    rw [SampleDirection.warm D x ht.1,profile,ite_eq_right ht.1.ne']
    exact j L hl T ht.1 ht.2

theorem poly (x : Coordinates g) (A : CrossPoly.Cover (region D)) (op : IsOpen D)
    (bd : Bornology.IsBounded D) (ne : D.Nonempty)
    (ro : interior (closure (region D)) = region D) (t₀ : ℝ) :
    Control bd True x (CrossPoly.area A) t₀ := by
  constructor
  · rw [CrossCriterion.zero]
    obtain ⟨C,hC,v⟩ := FacetCrossover.zero_crossover x.σ x.S A op bd ro x.haarChart x.lower
    exact ⟨1/5,C,by norm_num,hC,fun L hl => of_all op hl (v L hl).2⟩
  · obtain ⟨K,hK,j⟩ := FacetCrossover.expression_bound x.σ x.S A op bd ne ro
      x.haarChart x.lower t₀
    refine ⟨K,hK,?_⟩
    intro L hl T ht
    rw [SampleDirection.warm D x ht.1,profile,ite_eq_right ht.1.ne']
    exact j L hl T ht.1 ht.2

#print axioms smooth
#print axioms poly

end Lattice.CoolVariance
