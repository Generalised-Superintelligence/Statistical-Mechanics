module

public import Lattice.CoolEntropy

/-!
# From a shift average to the entropy defect along an arbitrary cooling sequence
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
namespace Lattice.CoolSequence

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

def defect (bd : Bornology.IsBounded D) (x : Coordinates g)
    (τ : Measure (Sphere (EuclideanSpace ℝ d))) (α b L T : ℝ)
    (θ : d → ℝ) (Q : Finset (Grid d) → ℝ) :=
  areaInv d L * Q (sites bd L θ) - law D x τ α b L T

theorem vanishing (large : Tendsto sizes atTop atTop) (cool : Tendsto temps atTop (𝓝 0))
    (hδ : 0 < δ) (C : ℝ) :
    Tendsto (fun i => C*(1/(sizes i)^δ+(temps i)^δ)) atTop (𝓝 0) := by
  have q := ((Real.continuousAt_rpow_const 0 δ (Or.inr hδ.le)).tendsto.comp cool)
  rw [Real.zero_rpow hδ.ne'] at q
  simpa only [Function.comp_def,add_zero,mul_zero] using
    (((CoolLimit.sizes hδ 1).comp large).add q).const_mul C

theorem averaged (op : IsOpen D) (u : 0 < t₀)
    (z : CoolEntropy.Estimate mg hα bd P x τ t₀ b)
    (large : Tendsto sizes atTop atTop) (pos : ∀ i, 0 ≤ temps i)
    (cool : Tendsto temps atTop (𝓝 0))
    (o : ∀ i, Observable (valid mg 0 (temps i)) hα (obs i)) :
    Tendsto (fun i => mean bd (obs i) (sizes i)-law D x τ α b (sizes i) (temps i))
      atTop (𝓝 0) := by
  obtain ⟨δ,C,_,hδ,_,_,h⟩ := z
  apply squeeze_zero_norm' _ (vanishing large cool hδ C)
  filter_upwards [large.eventually (eventually_ge_atTop 1), cool.eventually (gt_mem_nhds u)]
    with i hi ti
  rw [Real.norm_eq_abs]
  exact mean_bound op hi (h _ ⟨pos i,le_of_lt ti⟩ _ hi _ (o i)).1

theorem point (u : 0 < t₀) (z : CoolEntropy.Estimate mg hα bd P x τ t₀ b) (w : P)
    (large : Tendsto sizes atTop atTop) (pos : ∀ i, 0 ≤ temps i)
    (cool : Tendsto temps atTop (𝓝 0)) (shift : ∀ i, origins i ∈ unitCell)
    (o : ∀ i, Observable (valid mg 0 (temps i)) hα (obs i)) :
    Tendsto (fun i => defect bd x τ α b (sizes i) (temps i) (origins i) (obs i))
      atTop (𝓝 0) := by
  obtain ⟨δ,C,_,hδ,_,_,h⟩ := z
  apply squeeze_zero_norm' _ (vanishing large cool hδ C)
  filter_upwards [large.eventually (eventually_ge_atTop 1), cool.eventually (gt_mem_nhds u)]
    with i hi ti
  rw [Real.norm_eq_abs]
  exact (h _ ⟨pos i,le_of_lt ti⟩ _ hi _ (o i)).1.sample w _ (shift i)

theorem transfer (op : IsOpen D) (u : 0 < t₀)
    (z : CoolEntropy.Estimate mg hα bd P x τ t₀ b)
    (large : Tendsto sizes atTop atTop) (pos : ∀ i, 0 ≤ temps i)
    (cool : Tendsto temps atTop (𝓝 0))
    (o : ∀ i, Observable (valid mg 0 (temps i)) hα (obs i)) :
    Tendsto (fun i => defect bd x τ α b (sizes i) (temps i) (origins i) (obs i))
      atTop (𝓝 c) ↔
    Tendsto (fun i => error (obs i) bd (sizes i) (origins i)) atTop (𝓝 c) := by
  have a := averaged op u z large pos cool o
  constructor
  · intro k
    have j := k.sub a
    rw [sub_zero] at j
    apply j.congr
    intro i
    simp only [defect,mean,error]
    ring
  · intro k
    have j := k.add a
    rw [add_zero] at j
    apply j.congr
    intro i
    simp only [defect,mean,error]
    ring

#print axioms averaged
#print axioms point
#print axioms transfer

end Lattice.CoolSequence
