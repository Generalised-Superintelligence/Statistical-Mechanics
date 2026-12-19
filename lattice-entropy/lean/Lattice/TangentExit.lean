module

public import Lattice.TangentNull
public import Lattice.TangentStep
public import Lattice.RootSequence

/-!
# Convergence of a prescribed displacement for every sequence of shifts
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical ENNReal NNReal
open Lattice.OrderCost Lattice.SiteChange Lattice.LocalRule
open Lattice.RootOrder Lattice.RootSlices
open Lattice.RootBorel Lattice.RootBits
open scoped Pointwise
open Lattice.RootSelect Lattice.Crystal Lattice.ConvexSample Lattice.Rescale
open Lattice.ShiftTrace (cell_measurable sites_integrable cell_const)
open Lattice.RootMix
open Lattice.RootAverage
open Lattice.RootLimit
attribute [local instance] Lattice.RootLimit.state_borel
open Lattice.PlaneLimit Lattice.Atoms
open Lattice.RootNormal
open Lattice.RootPlane
open Lattice.RootMark
open Lattice.RootSide
open Lattice.RootProfile
open Lattice.RootTypical
open Lattice.RootIdentity
open Lattice.RootLayer
open Lattice.Sampling (volumeLoss)
open Lattice.TangentPath (turn)
open Lattice.TangentWidth (NoTie)
open Continuum.Directions (Sphere width)
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Lattice.ColdVariance (halfArea)
open scoped RealInnerProductSpace
open Lattice.TangentAverage (reversal)
open Lattice.TangentNull (FlatWidth)
namespace Lattice.TangentExit

variable {d : Type*} [Fintype d] {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  {D : Set (d → ℝ)} {bnd : Bornology.IsBounded D}
variable {a : ℕ → Frame bnd X} {ν : FiniteMeasure (State X d)} {C : ℝ}
variable {p : X → d → ℝ}
variable {U : Finset (Patch (region D))}

theorem vanishing [LinearOrder d] (A : Partition U) (sm : Smooth (region D))
    (l : Limit a p ν C) (f : RootNormal.Field D) {h : d → ℤ} (ne : h ≠ 0)
    (test : FlatWidth (halfArea A) h) :
    Tendsto (fun n => SamplingFloor.error (TangentStep.countAt h) bnd (a n).L (a n).θ)
      atTop (𝓝 0) := by
  have r := RootMark.formula l f (TangentStep.rule ne)
  have z : (∫ z, value (TangentStep.rule ne) (fun x => height (f.normal (p x))) z
      ∂(ν : Measure (State X d))) = 0 := by
    rw [← integral_zero (μ := (ν : Measure (State X d))) (G := ℝ)]
    refine integral_congr_ae ?_
    filter_upwards [typical l f,TangentNull.transverse A sm l f test] with z t nonzero
    rw [RootIdentity.identity _ _ _ t.2 (TangentStep.vacant ne)]
    exact TangentStep.vanishes ne nonzero t.2.first
  rwa [z] at r

variable {L : ℕ → ℝ} {θ : ℕ → d → ℝ}

theorem prescribed (A : Partition U) (op : IsOpen D) (bd : Bornology.IsBounded D)
    (sm : Smooth (region D)) (large : Tendsto L atTop atTop)
    (shift : ∀ i, θ i ∈ unitCell) {h : d → ℤ} (ne : h ≠ 0)
    (test : FlatWidth (halfArea A) h) :
    Tendsto (fun n => SamplingFloor.error (TangentStep.countAt h) bd (L n) (θ n))
      atTop (𝓝 0) := by
  let _ : LinearOrder d := LinearOrder.lift' (Fintype.equivFin d) (Fintype.equivFin d).injective
  obtain ⟨f⟩ := RootNormal.select bd sm
  apply Metric.tendsto_nhds.mpr
  intro ε he
  by_contra no
  obtain ⟨j,hj,bad⟩ := extraction_of_frequently_atTop (not_eventually.mp no)
  obtain ⟨R,C,a,ν,k,_,l,size,cell⟩ :=
    RootSequence.pick op bd sm (large.comp hj.tendsto_atTop) (θ := θ ∘ j) (fun _ => shift _)
  obtain ⟨n,good⟩ := (Metric.tendsto_nhds.mp (vanishing A sm l f ne test) ε he).exists
  rw [size,cell] at good
  exact bad (k n) good

theorem exits (A : Partition U) (op : IsOpen D) (bd : Bornology.IsBounded D)
    (sm : Smooth (region D)) (large : Tendsto L atTop atTop)
    (shift : ∀ i, θ i ∈ unitCell) {h : d → ℤ}
    (test : h ≠ 0 → FlatWidth (halfArea A) h) :
    Tendsto (fun n => areaInv d (L n) * (crossings (sites bd (L n) (θ n)) h : ℝ))
      atTop (𝓝 (width (halfArea A) (vec h))) := by
  by_cases z : h = 0
  · subst h
    have e (S : Finset (d → ℤ)) : crossings S 0 = 0 := by
      rw [crossings,Finset.card_eq_zero]
      ext i
      simp
    simp [e,vec,width]
  have t := (prescribed A op bd sm large shift z (test z)).add
    (TangentAverage.mean A op bd sm large h)
  rw [zero_add] at t
  apply t.congr'
  filter_upwards [large.eventually_gt_atTop 0] with n hn
  simp only [SamplingFloor.error,ShiftTrace.mean,TangentStep.countAt,
    PatternMeasure.mean_crossings op bd hn]
  ring

#print axioms exits

end Lattice.TangentExit
