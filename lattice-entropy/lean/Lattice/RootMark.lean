module

public import Lattice.RootNull

/-!
# Active sites marked by their macroscopic positions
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
namespace Lattice.RootMark

variable {d : Type*} [Fintype d] {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  {D : Set (d → ℝ)} {bnd : Bornology.IsBounded D}
variable {a : ℕ → Frame bnd X} {ν : FiniteMeasure (State X d)} {C : ℝ}

structure Positioned (a : ℕ → Frame bnd X) (p : X → d → ℝ) : Prop where
  iso : Isometry p
  base_eq : ∀ i, ∀ m ∈ (a i).V,
    p ((a i).mark m) = (a i).L⁻¹ • latticeCast m
  grows : Tendsto (fun i => (a i).L) atTop atTop

structure Limit (a : ℕ → Frame bnd X) (p : X → d → ℝ)
    (ν : FiniteMeasure (State X d)) (C : ℝ) : Prop extends Positioned a p where
  op : IsOpen D
  pos : 0 ≤ C
  card : ∀ n, areaInv d (a n).L * (a n).V.card ≤ C
  weak : Tendsto (fun n => mix (a n)) atTop (𝓝 ν)

variable {p : X → d → ℝ}

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
theorem slow (h : Positioned a p) : Slow a := by
  intro b δ hδ
  have lim : Tendsto (fun i => ‖(a i).L⁻¹ • latticeCast b‖) atTop (𝓝 0) := by
    simpa using (inv_smul_zero h.grows
      (v := fun _ => latticeCast b) (R := ‖latticeCast b‖) (by simp)).norm
  filter_upwards [lim.eventually (gt_mem_nhds hδ)] with i hi
  intro m hm hb
  rw [← h.iso.dist_eq,h.base_eq i m hm,h.base_eq i _ hb,dist_comm,dist_eq_norm,
    map_add,smul_add,add_sub_cancel_left]
  exact hi

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
theorem subsequence (h : Positioned a p) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Positioned (a ∘ k) p :=
  ⟨h.iso,fun i => h.base_eq (k i),h.grows.comp hk⟩

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
theorem center (h : Positioned a p) {m : ℕ → d → ℤ} (t : ∀ i, m i ∈ (a i).V)
    {x : X} (u : Tendsto (fun i => (a i).mark (m i)) atTop (𝓝 x)) :
    Tendsto (base (fun i => (a i).L) m) atTop (𝓝 (p x)) :=
  ((h.iso.continuous.tendsto x).comp u).congr fun i => h.base_eq _ _ (t i)

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [MetricSpace X] in
theorem live {m : ℕ → d → ℤ} (t : ∀ i, m i ∈ (a i).V) :
    ∀ i, ActiveTube.unstable ((a i).L • D) (m i) :=
  fun i => ((a i).exactV _).mp (t i)

theorem formula [LinearOrder d] {q : Finset (d → ℤ) → ℝ}
    (h : Limit a p ν C) (f : RootNormal.Field D) (r : Rule q) :
    Tendsto (fun i => SamplingFloor.error q bnd (a i).L (a i).θ) atTop
      (𝓝 (∫ z, value r (fun x => height (f.normal (p x))) z ∂(ν : Measure (State X d)))) :=
  RootLimit.formula r h.op (slow h.toPositioned) h.card h.weak
    (order_meas (f.measurable.comp h.iso.continuous.measurable))

#print axioms formula

end Lattice.RootMark
