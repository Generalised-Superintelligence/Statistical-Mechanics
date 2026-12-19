module

public import Lattice.RootLimit

/-!
# Limits of the finite measures are carried by actual limits of roots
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
namespace Lattice.RootCluster

variable {Z : Type*} [TopologicalSpace Z] [MetrizableSpace Z] [CompactSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] {μ : ℕ → FiniteMeasure Z} {ν : FiniteMeasure Z}

theorem support (l : Tendsto μ atTop (𝓝 ν)) (S : ℕ → Set Z)
    (h : ∀ n (U : Set Z), IsOpen U → Disjoint U (S n) → (μ n : Measure Z) U = 0) :
    ∀ᵐ z ∂(ν : Measure Z), ∃ (p : ℕ → ℕ) (x : ℕ → Z), Tendsto p atTop atTop ∧
      (∀ i, x i ∈ S (p i)) ∧ Tendsto x atTop (𝓝 z) := by
  let _ := TopologicalSpace.metrizableSpaceMetric Z
  let K (n : ℕ) := closure {z | ∃ i ≥ n, z ∈ S i}
  have aeK (n) : ∀ᵐ z ∂(ν : Measure Z), z ∈ K n := by
    have o : IsOpen (K n)ᶜ := isClosed_closure.isOpen_compl
    have e : ∀ᶠ i in atTop, μ i (K n)ᶜ ≤ 0 := by
      filter_upwards [eventually_ge_atTop n] with i hi
      have d : Disjoint (K n)ᶜ (S i) :=
        Set.disjoint_left.mpr fun _ hz a => hz (subset_closure ⟨i,hi,a⟩)
      simp [FiniteMeasure.coeFn_def,h i _ o d]
    have z := FiniteMeasure.apply_le_of_tendsto_of_isOpen l o e
    rw [ae_iff]
    change (ν : Measure Z) (K n)ᶜ = 0
    rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,nonpos_iff_eq_zero.mp z]
    rfl
  filter_upwards [ae_all_iff.mpr aeK] with z hz
  have close (n : ℕ) : ∃ y : Z, (∃ i ≥ n, y ∈ S i) ∧ dist z y < (1:ℝ)/(n+1) :=
    Metric.mem_closure_iff.mp (hz n) _ (by positivity)
  choose x hx distx using close
  choose p ge xp using hx
  refine ⟨p,x,tendsto_atTop_mono ge tendsto_id,xp,Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds he)] with i hi
  rw [dist_comm]
  exact (distx i).trans hi

variable {d : Type*} [Fintype d] {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  {D : Set (d → ℝ)} {bnd : Bornology.IsBounded D}

theorem roots (op : IsOpen D) {a : ℕ → Frame bnd X} {ρ : FiniteMeasure (State X d)}
    (l : Tendsto (fun n => mix (a n)) atTop (𝓝 ρ)) :
    ∀ᵐ z ∂(ρ : Measure (State X d)),
      ∃ (p : ℕ → ℕ) (m : ℕ → d → ℤ) (u : ℕ → d → ℝ),
        Tendsto p atTop atTop ∧ (∀ i, m i ∈ (a (p i)).V) ∧ (∀ i, u i ∈ unitCell) ∧
        Tendsto (fun i => atom (a (p i)) (m i) (u i)) atTop (𝓝 z) := by
  let S (n : ℕ) := {z | ∃ m ∈ (a n).V, ∃ u ∈ unitCell, atom (a n) m u = z}
  have h (n) (U) (o : IsOpen U) (dis : Disjoint U (S n)) :
      (mix (a n) : Measure (State X d)) U = 0 := by
    rw [apply_set (a n) op o.measurableSet]
    suffices ∀ m ∈ (a n).V, law d (atom (a n) m ⁻¹' U) = 0 by
      rw [Finset.sum_eq_zero this,mul_zero]
    intro m hm
    rw [law,Measure.restrict_apply ((atom_meas _ op _ ) o.measurableSet)]
    have e : atom (a n) m ⁻¹' U ∩ unitCell = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun u hu =>
        Set.disjoint_left.mp dis hu.1 ⟨m,hm,u,hu.2,rfl⟩
    rw [e,measure_empty]
  filter_upwards [support l S h] with z hz
  obtain ⟨p,x,t,s,c⟩ := hz
  choose m hm u hu e using s
  exact ⟨p,m,u,t,hm,hu,c.congr fun i => (e i).symm⟩

#print axioms roots

end Lattice.RootCluster
