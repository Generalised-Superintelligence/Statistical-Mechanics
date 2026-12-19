module

public import Lattice.LayerSupport
public import Lattice.LayerEmpirical
public import Lattice.CrystalLaw

/-!
# Directional defects and insertion costs use the same measure
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise
open Lattice.LocalRule (view)
open Lattice.RootBits Lattice.RootMix Lattice.RootMark Lattice.RootLayer
open Lattice.RootNormal (height)
attribute [local instance] Lattice.RootLimit.state_borel
open Lattice.Crystal Lattice.ConvexSample
open Lattice.RootNormal Lattice.RootPlane Lattice.RootSide
open Lattice.RootIdentity (Split)
open Lattice.LayerMove (move)
open Lattice.RootProfile (Ordered)
open Lattice.RootIntegral (sigma)
open Lattice.LayerStationary (Invariant)
open Lattice.LayerPair (rate)
open Lattice.Rescale Lattice.Atoms
open Continuum.Directions (width)
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Lattice.LevelChart (Coordinates lift)
open Lattice.CoolCriterion (exits)
open scoped ContDiff
namespace Lattice.LayerExit

variable {d : Type*} [Fintype d] {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  {D : Set (d → ℝ)} {bnd : Bornology.IsBounded D}
variable {a : ℕ → Frame bnd X} {ν : FiniteMeasure (State X d)} {C : ℝ}
variable {p : X → d → ℝ}
variable {U : Finset (Patch (region D))} {L : ℕ → ℝ} {θ : ℕ → d → ℝ}

theorem all_steps [LinearOrder d] (A : Partition U) (sm : Smooth (region D))
    (l : Limit a p ν C) (f : RootNormal.Field D) (h : d → ℤ) :
    exits bnd (Continuum.GraphArea.area A) (fun i => (a i).L)
      (fun i => (a i).θ) h (rate f (sigma ν p f) h) := by
  by_cases e : h = 0
  · subst h
    rw [exits,LayerPair.zero,add_zero]
    exact TangentExit.exits A l.op bnd sm l.grows (fun i => (a i).cell) (fun z => (z rfl).elim)
  have t := RootIntegral.limit l f (TangentStep.rule e) (TangentStep.vacant e)
  rw [LayerPair.integrate (LayerStationary.stationary f l) (RootIntegral.supported _ _ _) e] at t
  refine ((TangentAverage.mean A l.op bnd sm l.grows h).add t).congr ?_
  intro i
  have pos := zero_lt_one.trans_le (a i).large
  simp only [SamplingFloor.error,ShiftTrace.mean,TangentStep.countAt,
    PatternMeasure.mean_crossings l.op bnd pos]
  ring

variable [Nonempty d] [LinearOrder d]

/-- The law of partially filled layers belongs to the window. Changing
the dispersion, chemical potential or test requires no new extraction. -/
structure Joint (bd : Bornology.IsBounded D) (A : Partition U)
    (L : ℕ → ℝ) (θ : ℕ → d → ℝ) (f : RootNormal.Field D) (σ : Measure (Layer d)) : Prop where
  finite : IsFiniteMeasure σ
  samples : LayerEmpirical.FromSamples bd L θ f σ
  supported : ∀ᵐ z ∂σ, z ∈ valid f
  rational : ∀ᵐ z ∂σ, LayerSupport.Rational f (Continuum.GraphArea.area A) z
  stationary : Invariant f σ
  pairs : ∀ h, exits bd (Continuum.GraphArea.area A) L θ h (rate f σ h)
  traces : ∀ {g : UnitAddTorus d → ℝ} (mg : Measurable g),
    ContDiff ℝ ∞ (lift g) → SlabResponse.Regular g 0 → ∀ x : Coordinates g,
      RootCost.Represents mg bd x (Continuum.GraphArea.area A) L θ f σ

theorem joint (A : Partition U) (op : IsOpen D) (bd : Bornology.IsBounded D)
    (ne : D.Nonempty) (sm : Smooth (region D)) (large : Tendsto L atTop atTop)
    (cell : ∀ i, θ i ∈ unitCell) (f : RootNormal.Field D) :
    ∃ (k : ℕ → ℕ) (σ : Measure (Layer d)), StrictMono k ∧
      Joint bd A (L ∘ k) (θ ∘ k) f σ := by
  obtain ⟨_,_,a,ν,k,hk,l,e,t⟩ := RootSequence.pick op bd sm large cell
  have el : L ∘ k = (fun i => (a i).L) := funext fun i => (e i).symm
  have et : θ ∘ k = (fun i => (a i).θ) := funext fun i => (t i).symm
  refine ⟨k,sigma ν Subtype.val f,hk,?_⟩
  rw [el,et]
  refine ⟨inferInstance,LayerEmpirical.identify l f,RootIntegral.supported _ _ _,
    LayerSupport.supported A sm l f,LayerStationary.stationary f l,
    all_steps A sm l f,?_⟩
  intro g mg hg reg x
  have w := EdgeLaw.smooth mg hg reg x A op bd ne sm
  exact ⟨inferInstance,RootIntegral.supported _ _ _,
    fun {_} pos cool {_} hα {_} o r =>
      RootTransfer.entropy_cost l f sm (w.criterion hα) pos cool o r,
    fun {_} pos cool r =>
      RootTransfer.variance_cost (mg := mg) l f ne sm A x pos cool r⟩

#print axioms joint

end Lattice.LayerExit
