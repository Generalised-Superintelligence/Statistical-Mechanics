module

public import Lattice.RootProfile

/-!
# Typical active roots in a weak limit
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
namespace Lattice.RootTypical

variable {d : Type*} [Fintype d] {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  {D : Set (d → ℝ)} {bnd : Bornology.IsBounded D}
variable {a : ℕ → Frame bnd X} {ν : FiniteMeasure (State X d)} {C : ℝ}
variable {p : X → d → ℝ}

structure Typical (φ : Height d) (A B V : Set (d → ℤ)) : Prop extends Profile φ A B V where
  equal : ∀ i j, φ i = φ j → (i ∈ B ↔ j ∈ B)

theorem typical (h : Limit a p ν C) (f : RootNormal.Field D) :
    ∀ᵐ z ∂(ν : Measure (State X d)), p z.1 ∈ frontier D ∧
      Typical (height (f.normal (p z.1))) (bits z.2.1) (bits z.2.2.1) (bits z.2.2.2) := by
  filter_upwards [RootCluster.roots h.op h.weak,RootReference.full h f] with z hz he
  obtain ⟨k,m,u,hk,hm,hu,t⟩ := hz
  have pos := subsequence h.toPositioned hk
  have tend : Tendsto (fun n => (a (k n)).mark (m n)) atTop (𝓝 z.1) :=
    (continuous_fst.tendsto z).comp t
  have b := center pos hm tend
  have active := live (a := a ∘ k) hm
  have bd := boundary pos.grows active b
  have reg := f.regular _ bd
  obtain ⟨r,c,hr,cut⟩ := plane reg pos.grows active b
  refine ⟨bd,from_atoms (a := (a ∘ k) ∘ r) (u := u ∘ r) reg.1 cut
    (fun n => hu (r n)) (t.comp hr.tendsto_atTop),?_⟩
  intro i j e
  simp only [bit,he bd i j e]

#print axioms typical

end Lattice.RootTypical
