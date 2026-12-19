module

public import Lattice.RootCluster
public import Lattice.PlaneLimit

/-!
# Borel choice of an outward normal covector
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
namespace Lattice.RootNormal

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}

abbrev Covector (d : Type*) [Fintype d] := (d → ℝ) →L[ℝ] ℝ

def Regular (D : Set (d → ℝ)) (x : d → ℝ) (g : Covector d) :=
  g ≠ 0 ∧ ∃ F : (d → ℝ) → ℝ, HasStrictFDerivAt F g x ∧
    ∀ᶠ y in 𝓝 x, (y ∈ D ↔ F y < 0)

structure Field (D : Set (d → ℝ)) where
  normal : (d → ℝ) → Covector d
  measurable : Measurable normal
  regular : ∀ x ∈ frontier D, Regular D x (normal x)

theorem patch (smooth : Continuum.GraphWindow.Smooth (region D)) {x : d → ℝ}
    (hx : x ∈ frontier D) :
    ∃ F : (d → ℝ) → ℝ, ∀ᶠ y in 𝓝 x, Regular D y (fderiv ℝ F y) := by
  let e : (d → ℝ) ≃L[ℝ] EuclideanSpace ℝ d :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : d => ℝ)).symm
  have convert (z) : e z ∈ region D ↔ z ∈ D := by
    change e.symm (e z) ∈ D ↔ z ∈ D
    rw [e.symm_apply_apply]
  have hf : e x ∈ frontier (region D) := by
    rw [show region D = e.symm.toHomeomorph ⁻¹' D from rfl,
      ← e.symm.toHomeomorph.preimage_frontier]
    change e.symm (e x) ∈ frontier D
    rwa [e.symm_apply_apply]
  obtain ⟨G,hc,side⟩ := smooth _ hf
  let F := fun y => G.g (e y)
  refine ⟨F,?_⟩
  filter_upwards [e.continuousAt.eventually (hc.eventually (by norm_num)),
    e.continuousAt.eventually side.eventually_nhds] with y hy hs
  have a := (hy.hasStrictFDerivAt_fderiv (by norm_num)).comp y e.hasStrictFDerivAt
  have b : fderiv ℝ F y = (fderiv ℝ G.g (e y)).comp e.toContinuousLinearMap :=
    a.hasFDerivAt.fderiv
  rw [b]
  refine ⟨?_,F,a,?_⟩
  · intro h
    have t := DFunLike.congr_fun h (e.symm G.e)
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      e.apply_symm_apply,Continuum.GraphWindow.vertical G (hy.differentiableAt (by norm_num)),
      zero_apply] at t
    norm_num at t
  · exact (e.continuousAt.eventually hs).mono fun z hz => (convert z).symm.trans hz

theorem select (bd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (region D)) : Nonempty (Field D) := by
  let U := fun F : (d → ℝ) → ℝ => interior {x | Regular D x (fderiv ℝ F x)}
  have compact : IsCompact (frontier D) :=
    bd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨s,cover⟩ := compact.elim_finite_subcover U (fun _ => isOpen_interior)
    (fun x hx => by
      obtain ⟨F,u⟩ := patch smooth hx
      exact mem_iUnion.mpr ⟨F,mem_interior_iff_mem_nhds.mpr u⟩)
  have choose (t : Finset ((d → ℝ) → ℝ)) :
      ∃ g : (d → ℝ) → Covector d, Measurable g ∧
        ∀ x ∈ ⋃ F ∈ t, U F, Regular D x (g x) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨fun _ => 0,measurable_const,by simp⟩
    | @insert F t _ ih =>
      obtain ⟨g,m,h⟩ := ih
      refine ⟨fun x => if x ∈ U F then fderiv ℝ F x else g x,
        Measurable.ite isOpen_interior.measurableSet (measurable_fderiv ℝ F) m,?_⟩
      intro x hx
      dsimp only
      split
      · rename_i u
        exact interior_subset u
      · rename_i u
        exact h x (by simpa [u] using hx)
  obtain ⟨g,m,h⟩ := choose s
  exact ⟨g,m,fun x hx => h x (cover hx)⟩

def height (g : Covector d) : Height d := g.toLinearMap.toAddMonoidHom.comp latticeCast

theorem eval (g : Covector d) (i) : height g i = g (latticeCast i) := rfl

theorem height_meas {X : Type*} [MeasurableSpace X] {g : X → Covector d}
    (m : Measurable g) (h : d → ℤ) : Measurable (fun x => height (g x) h) :=
  (ContinuousLinearMap.measurable_apply (latticeCast h)).comp m

theorem order_meas [LinearOrder d] {X : Type*} [MeasurableSpace X] {g : X → Covector d}
    (m : Measurable g) : Measurable (fun x => mask (height (g x))) := by
  apply encode_meas
  intro i
  simp only [lower,key,mem_ofPred_eq,Prod.Lex.toLex_lt_toLex,map_zero]
  exact (measurableSet_lt (height_meas m i) measurable_const).union
    ((measurableSet_eq_fun (height_meas m i) measurable_const).inter
      (MeasurableSet.const _))

#print axioms select
#print axioms order_meas

end Lattice.RootNormal
