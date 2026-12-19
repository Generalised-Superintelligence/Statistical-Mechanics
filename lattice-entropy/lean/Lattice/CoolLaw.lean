module

public import Lattice.CoolCriterion

/-!
# Area estimates and the exit criterion with a coefficient given by a boundary limit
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
open Lattice.CoolVariance (profile Control atZero)
open Lattice.CoolRate (law)
open Continuum.Directions (width)
open Lattice.Atoms (vec)
open Lattice.SamplingFloor (error)
open Lattice.Symbol (filled)
open Lattice.ColdVariance (halfArea)
open Lattice.CoolSequence (defect)
namespace Lattice.CoolLaw

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {bd : Bornology.IsBounded D}
    {L T a b c C B η δ β t₀ : ℝ} {Q R : Finset (Grid d) → ℝ} {P : Prop}
variable {g e : UnitAddTorus d → ℝ} {μ α : ℝ}
    {U : Finset (Patch (region D))} {f : ℝ → ℝ}
    {τ : Measure (Sphere (EuclideanSpace ℝ d))}
variable {s t : UnitAddTorus d → ℝ}
    {mg : Measurable g} {hα : 0 < α} {p n K : ℝ}
variable {x : Coordinates g}
variable {sizes temps : ℕ → ℝ} {origins : ℕ → (d → ℝ)}
  {obs : ℕ → Finset (Grid d) → ℝ}

/-- Single coefficient and common dispersion coordinates, independent of the
temperature cap, sequence, and choice between the two traces. -/
structure Limits (mg : Measurable g) (hα : 0 < α) (bd : Bornology.IsBounded D)
    (P : Prop) (x : Coordinates g) (τ : Measure (Sphere (EuclideanSpace ℝ d))) (b : ℝ) : Prop where
  boundary : Tendsto (difference τ g α) (𝓝[>] 0) (𝓝 b)
  warm : ∀ t₀ : ℝ, SampleWarm.Estimate mg hα bd P x τ t₀
  cold : ∀ t₀ : ℝ, 0 < t₀ → CoolEntropy.Estimate mg hα bd P x τ t₀ b
  sequence : ∀ {L T : ℕ → ℝ} {θ : ℕ → d → ℝ} {Q : ℕ → Finset (Grid d) → ℝ},
    Tendsto L atTop atTop → (∀ i, 0 ≤ T i) → Tendsto T atTop (𝓝 0) →
    (∀ i, θ i ∈ unitCell) → (∀ i, Observable (valid mg 0 (T i)) hα (Q i)) →
    CoolCriterion.Result bd x τ α b L T θ Q

variable [Nonempty d]

theorem smooth (mg : Measurable g) (hg : ContDiff ℝ ∞ (lift g)) (reg : Regular g 0)
    (hα : 0 < α) (x : Coordinates g) (A : Partition U) (op : IsOpen D)
    (bd : Bornology.IsBounded D) (ne : D.Nonempty) (sm : Smooth (region D)) :
    ∃ b, Limits mg hα bd (Sections D) x (Continuum.GraphArea.area A) b := by
  have v {t : ℝ} (p : 0 < t) := CoolEntropy.smooth mg hg reg hα x A op bd ne sm p
  obtain ⟨b,p,j⟩ := v zero_lt_one
  refine ⟨b,p,SampleWarm.smooth mg hg reg hα x A op bd ne sm,?_,?_⟩
  · intro t ht
    obtain ⟨c,q,z⟩ := v ht
    rwa [tendsto_nhds_unique p q]
  · intro L T θ Q l pos c s o
    exact CoolCriterion.smooth_sequence A op ne sm zero_lt_one j l pos c s o

theorem poly (mg : Measurable g) (hg : ContDiff ℝ ∞ (lift g)) (reg : Regular g 0)
    (hα : 0 < α) (x : Coordinates g) (A : CrossPoly.Cover (region D)) (op : IsOpen D)
    (bd : Bornology.IsBounded D) (ne : D.Nonempty)
    (ro : interior (closure (region D)) = region D) :
    ∃ b, Limits mg hα bd True x (CrossPoly.area A) b := by
  have v {t : ℝ} (p : 0 < t) := CoolEntropy.poly mg hg reg hα x A op bd ne ro p
  obtain ⟨b,p,j⟩ := v zero_lt_one
  refine ⟨b,p,SampleWarm.poly mg hg reg hα x A op bd ne ro,?_,?_⟩
  · intro t ht
    obtain ⟨c,q,z⟩ := v ht
    rwa [tendsto_nhds_unique p q]
  · intro L T θ Q l pos c s o
    exact CoolCriterion.poly A op ne ro zero_lt_one j l pos c s o

#print axioms smooth
#print axioms poly

end Lattice.CoolLaw
