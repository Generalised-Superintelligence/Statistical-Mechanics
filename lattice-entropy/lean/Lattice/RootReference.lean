module

public import Lattice.RootMark

/-!
# A shift-averaged sample has no partially occupied tangent layer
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
namespace Lattice.RootReference

variable {d : Type*} [Fintype d] {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  {D : Set (d → ℝ)} {bnd : Bornology.IsBounded D}
variable {a : ℕ → Frame bnd X} {ν : FiniteMeasure (State X d)} {C : ℝ}
variable {p : X → d → ℝ}

def splitAt (i j : d → ℤ) : Set (State X d) := {z | z.2.2.1 i ≠ z.2.2.1 j}

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Fintype d] in
theorem open_split (i j : d → ℤ) : IsOpen (splitAt (X := X) i j) := by
  exact isOpen_ne_fun
    (show Continuous (fun z : State X d => z.2.2.1 i) from by fun_prop)
    (show Continuous (fun z : State X d => z.2.2.1 j) from by fun_prop)

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [MetricSpace X] in
theorem small {m : ℕ → d → ℤ} {g : Covector d} {c : ℝ} (ne : g ≠ 0)
    (flat : Flat D (fun n => (a n).L) m g c)
    {i j : d → ℤ} (tie : height g i = height g j) {δ : ℝ} (pδ : 0 < δ) :
    ∀ᶠ n in atTop, (law d).real (atom (a n) (m n) ⁻¹' splitAt i j) ≤ δ := by
  obtain ⟨ε,he,B,_,le,fin,gap⟩ := PlaneCut.small_bad g ne {i} c pδ
  filter_upwards [flat i ε he,flat j ε he] with n h k
  have sub : (atom (a n) (m n) ⁻¹' splitAt i j) ∩ unitCell ⊆ B := by
    rintro u ⟨hu,hc⟩
    by_contra bad
    have b : ‖u‖ ≤ 3 := (cell_norm hc).trans (by norm_num)
    have x := h u b
    have y := k u b
    rw [← tie] at y
    have r := gap u hc bad i (by simp)
    rw [map_add,← eval] at r
    change ref D (a n).L (m n) u i ≠ ref D (a n).L (m n) u j at hu
    apply hu
    rcases lt_abs.mp r with z | z
    · have hi := x.2 (by linarith)
      have hj := y.2 (by linarith)
      simp [ref,encode,hi,hj,-map_add]
    · have hi := x.1 (by linarith)
      have hj := y.1 (by linarith)
      simp [ref,encode,hi,hj,-map_add]
  rw [law,Measure.real,Measure.restrict_apply' cell_measurable]
  exact (ENNReal.toReal_mono fin (measure_mono sub)).trans le

theorem full (h : Limit a p ν C) (f : RootNormal.Field D) :
    ∀ᵐ z ∂(ν : Measure (State X d)), p z.1 ∈ frontier D →
      ∀ i j, height (f.normal (p z.1)) i = height (f.normal (p z.1)) j →
        z.2.2.1 i = z.2.2.1 j := by
  suffices ∀ i j, ∀ᵐ z ∂(ν : Measure (State X d)), p z.1 ∈ frontier D →
      height (f.normal (p z.1)) i = height (f.normal (p z.1)) j →
        z.2.2.1 i = z.2.2.1 j by
    filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (this i))] with z hz
    exact fun k i j => hz i j k
  intro i j
  let K := {x | p x ∈ frontier D ∧ height (f.normal (p x)) i = height (f.normal (p x)) j}
  rw [ae_iff]
  apply measure_mono_null _ (RootNull.vanish h.op h.pos h.card h.weak (open_split i j) K ?_)
  · intro z hz
    simp only [mem_ofPred_eq,not_forall] at hz
    exact ⟨⟨hz.1,hz.2.1⟩,hz.2.2⟩
  intro x hx δ pδ k m hk hm t
  have pos := subsequence h.toPositioned hk
  have reg := f.regular _ hx.1
  obtain ⟨j',c,_,flat⟩ := plane reg pos.grows (live (a := a ∘ k) hm) (center pos hm t)
  obtain ⟨n,w⟩ := (small (a := (a ∘ k) ∘ j') reg.1 flat hx.2 pδ).exists
  exact ⟨j' n,w⟩

#print axioms full

end Lattice.RootReference
