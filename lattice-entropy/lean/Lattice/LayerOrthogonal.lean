module

public import Lattice.LayerSlice
public import Lattice.LayerHeights

/-!
# Joint tangencies in the limiting sample and on the surface
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise ENNReal
open Lattice.RootBits Lattice.RootMix Lattice.RootMark Lattice.RootLayer
attribute [local instance] Lattice.RootLimit.state_borel
open Lattice.Crystal Lattice.ConvexSample Lattice.RootNormal
open Lattice.RootIdentity (Split)
open Lattice.LayerMove (move live)
open Lattice.RootIntegral (sigma)
open Lattice.Atoms (vec region)
open Lattice.RootTypical (typical)
open Lattice.TangentPath (turn)
open Lattice.TangentAverage (reversal)
open Lattice.ColdVariance (halfArea)
open Lattice.LayerSlice (Directions plane response narrow)
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open scoped RealInnerProductSpace
namespace Lattice.LayerOrthogonal

variable {d : Type*} [Fintype d] {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  {D : Set (d → ℝ)} {bnd : Bornology.IsBounded D}
variable {a : ℕ → Frame bnd X} {ν : FiniteMeasure (State X d)} {C : ℝ}
variable {p : X → d → ℝ} {f : RootNormal.Field D}
variable {U : Finset (Patch (region D))} {F : Finset (d → ℤ)}

def misses (τ : Measure (Directions d)) (F : Finset (d → ℤ)) :=
  ∀ᵐ u ∂τ, ∃ h ∈ F, u ∉ plane h

def common (f : RootNormal.Field D) (p : X → d → ℝ) (S : Set (State X d)) :
    AddSubgroup (d → ℤ) where
  carrier := {w | ∀ z ∈ S, height (f.normal (p z.1)) w = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun a b z hz => by rw [map_add,a z hz,b z hz,add_zero]
  neg_mem' := fun a z hz => by rw [map_neg,a z hz,neg_zero]

/-- A change in the uniformly shifted sample forces a reversal across
every lattice step that is tangent throughout the event. -/
theorem reversal_bound (A : Partition U) (sm : Smooth (region D)) (l : Limit a p ν C)
    (f : RootNormal.Field D) {S : Set (State X d)} (ms : MeasurableSet S)
    (v : d → ℤ) (flip : ∀ z ∈ S, ¬ (0 ∈ bits z.2.2.1 ↔ v ∈ bits z.2.2.1))
    (h : d → ℤ) (hg : h ∈ common f p S) :
    (ν : Measure (State X d)).real S ≤ response (halfArea A) h v := by
  have b := TangentAverage.limit A sm l (h+v) (h-v)
  have e : vec (h+v) = vec h + vec v := by simp [vec,WithLp.toLp_add]
  have g : vec (h-v) = vec h - vec v := by simp [vec,WithLp.toLp_sub]
  rw [e,g,TangentWidth.integral_form] at b
  refine le_trans ?_ b
  rw [← integral_indicator_one ms]
  refine integral_mono_ae ((integrable_const (1:ℝ)).indicator ms)
    ((TangentAverage.continuous _ _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ?_
  filter_upwards [typical l f] with z hz
  by_cases w : z ∈ S
  · rw [indicator_of_mem w]
    simpa using (TangentNull.forced hz.2 (hg z w) (flip z w) 1).ge
  · rw [indicator_of_notMem w]
    unfold reversal turn
    split <;> simp

theorem constant (A : Partition U) (sm : Smooth (region D)) (l : Limit a p ν C)
    (f : RootNormal.Field D) (test : misses (halfArea A) F) (v : d → ℤ) :
    ∀ᵐ z ∂(ν : Measure (State X d)), (∀ h ∈ F, height (f.normal (p z.1)) h = 0) →
      (0 ∈ bits z.2.2.1 ↔ v ∈ bits z.2.2.1) := by
  let S := {z : State X d | ¬ ((∀ h ∈ F, height (f.normal (p z.1)) h = 0) →
      (0 ∈ bits z.2.2.1 ↔ v ∈ bits z.2.2.1))}
  have mem (w) : MeasurableSet {z : State X d | w ∈ bits z.2.2.1} :=
    measurableSet_eq_fun (show Measurable (fun z : State X d => z.2.2.1 w) from
      (by fun_prop : Continuous (fun z : State X d => z.2.2.1 w)).measurable) measurable_const
  have m : MeasurableSet {z : State X d | ∀ h ∈ F, height (f.normal (p z.1)) h = 0} := by
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun h => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (height_meas
        (f.measurable.comp (l.iso.continuous.measurable.comp measurable_fst)) h) measurable_const
  have ms : MeasurableSet S := (m.imp ((mem 0).iff (mem v))).compl
  rw [ae_iff]
  change (ν : Measure (State X d)) S = 0
  rw [← measureReal_eq_zero_iff]
  have g : ∀ i ∈ F, i ∈ common f p S := fun i e z y => (not_imp.mp y).1 i e
  apply le_antisymm _ measureReal_nonneg
  exact narrow _ v F g (halfArea A) (reversal_bound A sm l f ms v
    (fun _ y => (not_imp.mp y).2)) test

theorem transfer (A : Partition U) (sm : Smooth (region D))
    (l : Limit a p ν C) (f : RootNormal.Field D) (test : misses (halfArea A) F) :
    ∀ᵐ z ∂(ν : Measure (State X d)), ¬ ∀ h ∈ F, height (f.normal (p z.1)) h = 0 := by
  filter_upwards [ae_all_iff.mpr (constant A sm l f test),typical l f] with z u t
  intro tie
  obtain ⟨⟨i,hi⟩,j,hj⟩ := t.2.varies
  exact hj ((u j tie).mp ((u i tie).mpr hi))

#print axioms transfer

end Lattice.LayerOrthogonal
