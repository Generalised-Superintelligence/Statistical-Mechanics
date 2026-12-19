module

public import Lattice.TangentAverage

/-!
# A directional width test excludes ties in the active-root law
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
namespace Lattice.TangentNull

variable {d : Type*} [Fintype d] {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  {D : Set (d → ℝ)} {bnd : Bornology.IsBounded D}
variable {a : ℕ → Frame bnd X} {ν : FiniteMeasure (State X d)} {C : ℝ}
variable {p : X → d → ℝ}
variable {U : Finset (Patch (region D))}

def FlatWidth (σ : Measure (Sphere (EuclideanSpace ℝ d))) (h : d → ℤ) :=
  ∀ v : d → ℤ, Tendsto (fun k : ℕ => TangentWidth.excess σ
    ((k:ℝ) • vec h + vec v) ((k:ℝ) • vec h - vec v)) atTop (𝓝 0)

theorem flat_of_null {σ : Measure (Sphere (EuclideanSpace ℝ d))} [IsFiniteMeasure σ]
    {h : d → ℤ} (t : NoTie σ (vec h)) : FlatWidth σ h :=
  fun v => TangentWidth.zero t (vec v)

omit [Fintype d] [MetricSpace X] [BorelSpace X] [MeasurableSpace X] [CompactSpace X] in
theorem forced {φ : Height d} {z : State X d}
    (t : Typical φ (bits z.2.1) (bits z.2.2.1) (bits z.2.2.2))
    {h v : d → ℤ} (tied : φ h = 0) (diff : ¬ (0 ∈ bits z.2.2.1 ↔ v ∈ bits z.2.2.1))
    (k : ℕ) : reversal (k • h + v) (k • h - v) z = 1 := by
  have mid := t.equal (k • h + v) v (by simp [map_nsmul,tied,-nsmul_eq_mul])
  have ends := t.equal 0 (k • h + v + (k • h - v)) (by simp [map_nsmul,tied,-nsmul_eq_mul])
  exact ite_eq_left ⟨ends,fun w => diff (w.trans mid)⟩

theorem constant (A : Partition U) (sm : Smooth (region D)) (l : Limit a p ν C)
    (f : RootNormal.Field D) {h : d → ℤ} (test : FlatWidth (halfArea A) h) (v : d → ℤ) :
    ∀ᵐ z ∂(ν : Measure (State X d)), height (f.normal (p z.1)) h = 0 →
      (0 ∈ bits z.2.2.1 ↔ v ∈ bits z.2.2.1) := by
  let S := {z : State X d | ¬ (height (f.normal (p z.1)) h = 0 →
      (0 ∈ bits z.2.2.1 ↔ v ∈ bits z.2.2.1))}
  have mem (w) : MeasurableSet {z : State X d | w ∈ bits z.2.2.1} :=
    measurableSet_eq_fun (show Measurable (fun z : State X d => z.2.2.1 w) from
      (by fun_prop : Continuous (fun z : State X d => z.2.2.1 w)).measurable) measurable_const
  have ms : MeasurableSet S :=
    ((measurableSet_eq_fun (height_meas
      (f.measurable.comp (l.iso.continuous.measurable.comp measurable_fst)) h)
        measurable_const).imp ((mem 0).iff (mem v))).compl
  rw [ae_iff]
  change (ν : Measure (State X d)) S = 0
  rw [← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  apply ge_of_tendsto (test v)
  filter_upwards with k
  let i := k • h + v
  let j := k • h - v
  have b := TangentAverage.limit A sm l i j
  have e : vec i = (k:ℝ) • vec h + vec v := by
    change vec (k • h+v) = _
    rw [← TubeCounting.direction_scale]
    simp [vec,WithLp.toLp_add]
  have g : vec j = (k:ℝ) • vec h - vec v := by
    change vec (k • h-v) = _
    rw [← TubeCounting.direction_scale]
    simp [vec,WithLp.toLp_sub]
  rw [e,g] at b
  refine le_trans ?_ b
  rw [← integral_indicator_one ms]
  refine integral_mono_ae ((integrable_const (1:ℝ)).indicator ms)
    ((TangentAverage.continuous i j).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ?_
  filter_upwards [typical l f] with z hz
  by_cases w : z ∈ S
  · have t := not_imp.mp w
    rw [indicator_of_mem w]
    exact (forced hz.2 t.1 t.2 k).ge
  · rw [indicator_of_notMem w]
    unfold reversal turn
    split <;> simp

theorem transverse (A : Partition U) (sm : Smooth (region D)) (l : Limit a p ν C)
    (f : RootNormal.Field D) {h : d → ℤ} (test : FlatWidth (halfArea A) h) :
    ∀ᵐ z ∂(ν : Measure (State X d)), height (f.normal (p z.1)) h ≠ 0 := by
  filter_upwards [ae_all_iff.mpr (constant A sm l f test),typical l f] with z u t
  intro tie
  obtain ⟨⟨i,hi⟩,j,hj⟩ := t.2.varies
  exact hj ((u j tie).mp ((u i tie).mpr hi))

#print axioms transverse

end Lattice.TangentNull
