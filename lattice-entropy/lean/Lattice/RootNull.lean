module

public import Lattice.RootPlane

/-!
# Passing a local rare-event bound to the limiting root measure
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
namespace Lattice.RootNull

variable {d : Type*} [Fintype d] {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  {D : Set (d → ℝ)} {bnd : Bornology.IsBounded D}
variable {a : ℕ → Frame bnd X} {ν : FiniteMeasure (State X d)} {C : ℝ}

theorem open_estimate (op : IsOpen D)
    (mass : ∀ n, areaInv d (a n).L * (a n).V.card ≤ C)
    (l : Tendsto (fun n => mix (a n)) atTop (𝓝 ν))
    {T : Set (State X d)} (o : IsOpen T) {δ : ℝ} (p : 0 < δ)
    (s : ∀ᶠ n in atTop, ∀ m ∈ (a n).V, (law d).real (atom (a n) m ⁻¹' T) ≤ δ) :
    (ν : Measure (State X d)) T ≤ ENNReal.ofReal (C*δ) := by
  rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,← ENNReal.coe_toNNReal
    (ENNReal.ofReal_ne_top : ENNReal.ofReal (C*δ) ≠ ⊤),ENNReal.coe_le_coe]
  apply FiniteMeasure.apply_le_of_tendsto_of_isOpen l o
  filter_upwards [s] with n hn
  rw [← ENNReal.coe_le_coe,FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ENNReal.coe_toNNReal ENNReal.ofReal_ne_top,apply_set _ op o.measurableSet]
  have b : ∑ m ∈ (a n).V, law d (atom (a n) m ⁻¹' T) ≤
      ∑ _m ∈ (a n).V, ENNReal.ofReal δ := by
    apply Finset.sum_le_sum
    intro m hm
    rw [← ofReal_measureReal (measure_ne_top (law d) _)]
    exact ENNReal.ofReal_le_ofReal (hn m hm)
  refine (mul_le_mul_right b _).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← mul_assoc,
    ← ENNReal.ofReal_mul (ShiftTrace.area_nonnegative (a n).large),
    ← ENNReal.ofReal_mul (mul_nonneg (ShiftTrace.area_nonnegative (a n).large)
      (Nat.cast_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mass n) p.le)

theorem vanish (op : IsOpen D) (c : 0 ≤ C)
    (mass : ∀ n, areaInv d (a n).L * (a n).V.card ≤ C)
    (l : Tendsto (fun n => mix (a n)) atTop (𝓝 ν))
    {T : Set (State X d)} (o : IsOpen T) (K : Set X)
    (rare : ∀ x ∈ K, ∀ δ : ℝ, 0 < δ → ∀ (p : ℕ → ℕ) (m : ℕ → d → ℤ),
      Tendsto p atTop atTop → (∀ i, m i ∈ (a (p i)).V) →
      Tendsto (fun i => (a (p i)).mark (m i)) atTop (𝓝 x) →
      ∃ i, (law d).real (atom (a (p i)) (m i) ⁻¹' T) ≤ δ) :
    (ν : Measure (State X d)) {z | z.1 ∈ K ∧ z ∈ T} = 0 := by
  rw [← measureReal_eq_zero_iff]
  apply tiny (C := C)
  intro δ pos
  let U (N : ℕ) := interior {x | ∀ n ≥ N, ∀ m ∈ (a n).V, (a n).mark m = x →
    (law d).real (atom (a n) m ⁻¹' T) ≤ δ}
  have cover : K ⊆ ⋃ N, U N := by
    intro x hx
    by_contra no
    have fail (i : ℕ) : ∃ n ≥ i, ∃ m ∈ (a n).V, dist ((a n).mark m) x < 1/(i+1:ℝ)
        ∧ δ < (law d).real (atom (a n) m ⁻¹' T) := by
      by_contra! yes
      apply no
      refine mem_iUnion.mpr ⟨i,mem_interior_iff_mem_nhds.mpr ?_⟩
      filter_upwards [Metric.ball_mem_nhds x (show 0 < 1/(i+1:ℝ) by positivity)] with y hy
      exact fun n hn m hm eq => yes n hn m hm (eq.symm ▸ Metric.mem_ball.mp hy)
    choose p hp m hm distm big using fail
    have t : Tendsto (fun i => (a (p i)).mark (m i)) atTop (𝓝 x) := by
      apply Metric.tendsto_nhds.mpr
      intro ε he
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
        (gt_mem_nhds he)] with i hi
      exact (distm i).trans hi
    obtain ⟨i,h⟩ := rare x hx δ pos p m (tendsto_atTop_mono hp tendsto_id) hm t
    exact (big i).not_ge h
  let E (N) := Prod.fst ⁻¹' U N ∩ T
  have mono : Monotone E := by
    intro n j le z hz
    refine ⟨?_,hz.2⟩
    change z.1 ∈ U j
    have old : z.1 ∈ U n := hz.1
    unfold U at old ⊢
    refine interior_mono ?_ old
    intro y h i hi
    exact h i (le.trans hi)
  have sub : {z : State X d | z.1 ∈ K ∧ z ∈ T} ⊆ ⋃ n, E n := by
    rintro z ⟨hz,zt⟩
    obtain ⟨i,u⟩ := mem_iUnion.mp (cover hz)
    exact mem_iUnion.mpr ⟨i,u,zt⟩
  rw [abs_of_nonneg measureReal_nonneg]
  apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg c pos.le)
  refine (measure_mono sub).trans ?_
  rw [mono.measure_iUnion]
  apply iSup_le
  intro n
  apply open_estimate op mass l ((isOpen_interior.preimage continuous_fst).inter o) pos
  filter_upwards [eventually_ge_atTop n] with i hi
  intro m hm
  by_cases w : (a i).mark m ∈ U n
  · exact (measureReal_mono (preimage_mono inter_subset_right)).trans
      (interior_subset w i hi m hm rfl)
  · have e : atom (a i) m ⁻¹' E n = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ h => w h.1
    change (law d).real (atom (a i) m ⁻¹' E n) ≤ _
    rw [e,measureReal_empty]
    exact pos.le

#print axioms vanish

end Lattice.RootNull
