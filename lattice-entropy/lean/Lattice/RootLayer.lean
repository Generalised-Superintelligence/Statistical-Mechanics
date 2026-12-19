module

public import Lattice.RootIdentity

/-!
# The finite measure of partial layers and its cost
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
namespace Lattice.RootLayer

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}

abbrev Layer (d : Type*) := (d → ℝ) × Pattern d

def valid (f : RootNormal.Field D) : Set (Layer d) := {z |
  z.1 ∈ frontier D ∧ Ordered (height (f.normal z.1)) (bits z.2) ∧
    Split (height (f.normal z.1)) (bits z.2)}

def proj {X : Type*} (p : X → d → ℝ) (z : State X d) : Layer d := (p z.1,z.2.1)

omit [Fintype d] in
theorem proj_meas {X : Type*} [MeasurableSpace X] {p : X → d → ℝ} (m : Measurable p) :
    Measurable (proj p) :=
  (m.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)

omit [Fintype d] in
theorem occupied (i : d → ℤ) : MeasurableSet {z : Layer d | i ∈ bits z.2} :=
  measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd) measurable_const

theorem valid_meas (f : RootNormal.Field D) : MeasurableSet (valid f) := by
  have m := fun i => height_meas
    (f.measurable.comp (measurable_fst : Measurable (Prod.fst : Layer d → _))) i
  suffices meas : MeasurableSet {z : Layer d | Ordered (height (f.normal z.1)) (bits z.2)} ∧
      MeasurableSet {z : Layer d | Split (height (f.normal z.1)) (bits z.2)} from
    (isClosed_frontier.measurableSet.preimage measurable_fst).inter (meas.1.inter meas.2)
  constructor
  · unfold Ordered
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    exact (measurableSet_lt (m i) (m j)).imp ((occupied j).imp (occupied i))
  · unfold Split
    rw [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro i
    exact (measurableSet_eq_fun (m i) measurable_const).inter
      ((occupied i).iff (occupied 0)).compl

variable [LinearOrder d] {q : Finset (d → ℤ) → ℝ}

def cost (f : RootNormal.Field D) (r : Rule q) (z : Layer d) :=
  increment r (height (f.normal z.1)) (bits z.2)

theorem cost_meas (f : RootNormal.Field D) (r : Rule q) :
    Measurable (cost f r) := by
  let φ (z : Layer d) := height (f.normal z.1)
  have m : Measurable (fun z => mask (φ z)) :=
    order_meas (f.measurable.comp measurable_fst)
  have first : Measurable (fun z : Layer d => r.γ (lower (φ z) ∩ bits z.2)) := by
    have a : Measurable (fun z : Layer d => encode (lower (φ z) ∩ bits z.2)) := by
      apply encode_meas
      intro i
      have w := measurableSet_eq_fun (measurable_pi_iff.mp m i) (measurable_const (a := true))
      have v : MeasurableSet {z | i ∈ lower (φ z)} := by simpa [mask,encode] using w
      exact v.inter (occupied i)
    simpa only [Function.comp_def,decode] using (gamma r).measurable.comp a
  have last : Measurable (fun z => r.γ (lower (φ z))) := by
    simpa only [Function.comp_def,mask,decode] using (gamma r).measurable.comp m
  exact Measurable.ite (occupied 0) (first.sub last) measurable_const

theorem cost_bound (f : RootNormal.Field D) (r : Rule q) (z : Layer d) :
    |cost f r z| ≤ 2*r.K := by
  unfold cost increment
  split
  · rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (r.capped _) (r.capped _))
  · rw [abs_zero]
    exact mul_nonneg (by norm_num) r.k0

#print axioms cost_meas

end Lattice.RootLayer
