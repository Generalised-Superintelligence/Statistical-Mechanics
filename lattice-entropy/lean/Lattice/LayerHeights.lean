module

public import Lattice.LayerPacking
public import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete

/-!
# The occupied and vacant sites on a tangent layer require a discrete group of heights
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
open Lattice.LayerPacking
namespace Lattice.LayerHeights

variable {d : Type*} [Fintype d] {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  {D : Set (d → ℝ)} {bnd : Bornology.IsBounded D}
variable {a : ℕ → Frame bnd X} {ν : FiniteMeasure (State X d)} {C : ℝ}
variable {p : X → d → ℝ} {f : RootNormal.Field D} {k h : d → ℤ}

def thin (f : RootNormal.Field D) (k : d → ℤ) (n : ℕ) (h : d → ℤ) :=
  {x | 0 < height (f.normal x) h ∧
    3*(n:ℝ)*height (f.normal x) h < height (f.normal x) k}

theorem measurable (f : RootNormal.Field D) (k : d → ℤ) (n : ℕ) (h : d → ℤ) :
    MeasurableSet (thin f k n h) := by
  have m := height_meas f.measurable
  exact (measurableSet_lt measurable_const (m h)).inter
    (measurableSet_lt (measurable_const.mul (m h)) (m k))

/-- The small step can depend on the boundary point. Partition by the
first step that works, then sum the bounds on the disjoint pieces. -/
theorem count (l : Limit a p ν C) (f : RootNormal.Field D)
    (nk : ‖latticeCast k‖ ≤ 1) (n : ℕ) :
    (n:ℝ≥0∞) * sigma ν p f (above (⋃ h, thin f k n h)) ≤
      (ν : Measure (State X d)) univ := by
  obtain ⟨r,hr⟩ := exists_surjective_nat (d → ℤ)
  let B := fun i => thin f k n (r i)
  let V := fun i => above (disjointed B i)
  have m := MeasurableSet.disjointed (show ∀ i, MeasurableSet (B i) from fun _ => measurable ..)
  have ms (i) : MeasurableSet (V i) := measurable_fst (m i)
  have pair : Pairwise (Function.onFun Disjoint V) := by
    intro i j ne
    exact Set.disjoint_left.mpr fun z a b => Set.disjoint_left.mp
      (disjoint_disjointed B ne) (show z.1 ∈ _ from a) (show z.1 ∈ _ from b)
  have eq : above (⋃ h, thin f k n h) = ⋃ i, V i := by
    rw [← hr.iUnion_comp (thin f k n)]
    change above (⋃ i, B i) = _
    rw [← iUnion_disjointed (f := B),above,preimage_iUnion]
    rfl
  let ρ := (ν : Measure (State X d)).map (proj p)
  rw [eq,measure_iUnion pair ms,← ENNReal.tsum_mul_left]
  calc
    _ ≤ ∑' i, ρ (V i) := by
      apply tsum_le_tsum
      exact fun i => packed (h := r i) l (m i) nk n (fun _ b => disjointed_subset B _ b)
    _ = ρ (⋃ i, V i) := (measure_iUnion pair ms).symm
    _ ≤ ρ univ := measure_mono (subset_univ _)
    _ = _ := Measure.map_apply_of_aemeasurable
      (proj_meas l.iso.continuous.measurable).aemeasurable MeasurableSet.univ

theorem bounded (l : Limit a p ν C) (f : RootNormal.Field D)
    (nk : ‖latticeCast k‖ ≤ 1) :
    ∀ᵐ z ∂sigma ν p f, 0 < height (f.normal z.1) k →
      ¬ Dense (↑(height (f.normal z.1)).range : Set ℝ) := by
  rw [ae_iff]
  let S := {z : Layer d | ¬ (0 < height (f.normal z.1) k →
    ¬ Dense (↑(height (f.normal z.1)).range : Set ℝ))}
  change sigma ν p f S = 0
  by_contra b
  have a := ENNReal.toReal_pos b (measure_ne_top _ _)
  obtain ⟨n,t⟩ := exists_nat_gt (((ν : Measure (State X d)) univ).toReal/(sigma ν p f S).toReal)
  have sub : S ⊆ above (⋃ h, thin f k (n+1) h) := by
    intro z bz
    have p : 0 < height (f.normal z.1) k := by
      by_contra q
      exact bz fun w => (q w).elim
    have d := Classical.byContradiction fun q => bz fun _ => q
    have c : 0 < 3*((n+1:ℕ):ℝ) := by positivity
    obtain ⟨u,mem,y,w⟩ := Dense.exists_between d (div_pos p c)
    obtain ⟨h,rfl⟩ := AddMonoidHom.mem_range.mp mem
    exact mem_iUnion.mpr ⟨h,y,by rw [mul_comm];exact (lt_div_iff₀ c).mp w⟩
  have u := ENNReal.toReal_mono (measure_ne_top _ _) <|
    (mul_le_mul_right (measure_mono sub) ((n+1:ℕ):ℝ≥0∞)).trans (count l f nk (n+1))
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast] at u
  push_cast at u
  nlinarith [(div_lt_iff₀ a).mp t]

/-- Almost every partially filled layer has heights in a cyclic subgroup. -/
theorem cyclic (l : Limit a p ν C) (f : RootNormal.Field D) :
    ∀ᵐ z ∂sigma ν p f, IsAddCyclic (height (f.normal z.1)).range := by
  have u (k : d → ℤ) : ∀ᵐ z ∂sigma ν p f, ‖latticeCast k‖ ≤ 1 →
      0 < height (f.normal z.1) k → ¬ Dense (↑(height (f.normal z.1)).range : Set ℝ) := by
    by_cases w : ‖latticeCast k‖ ≤ 1
    · exact (bounded l f w).mono fun _ h _ => h
    exact ae_of_all _ fun _ h => (w h).elim
  filter_upwards [ae_all_iff.mpr u,RootIntegral.supported ν p f] with z all hz
  obtain ⟨k,w,t⟩ := RootSide.positive_unit _ (f.regular z.1 hz.1).1
  exact (AddSubgroup.dense_or_isCyclic _).resolve_left (all k w t)

#print axioms cyclic

end Lattice.LayerHeights
