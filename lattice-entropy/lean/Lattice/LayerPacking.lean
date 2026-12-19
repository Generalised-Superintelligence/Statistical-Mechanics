module

public import Lattice.LayerLive
public import Lattice.LayerStationary

/-!
# Counting distinct heights in the finite law of active sites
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
namespace Lattice.LayerPacking

variable {d : Type*} [Fintype d] {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  {D : Set (d → ℝ)} {bnd : Bornology.IsBounded D}
variable {a : ℕ → Frame bnd X} {ν : FiniteMeasure (State X d)} {C : ℝ}
variable {p : X → d → ℝ} {f : RootNormal.Field D} {k h : d → ℤ}

/-- At most one height of an ordered binary pattern is partially filled. -/
theorem unique_height {z : Layer d} {i j : d → ℤ}
    (u : move i z ∈ valid f) (v : move j z ∈ valid f) :
    height (f.normal z.1) i = height (f.normal z.1) j := by
  let φ := height (f.normal z.1)
  have ge (x y : d → ℤ) (s : move x z ∈ valid f) (t : move y z ∈ valid f) :
      φ y ≤ φ x := by
    by_contra! e
    obtain ⟨_,a,ea,na⟩ := LayerLive.both s.2.2
    obtain ⟨⟨b,eb,mb⟩,_⟩ := LayerLive.both t.2.2
    have lt : φ a < φ (y+b-x) := by
      change φ a = 0 at ea
      change φ b = 0 at eb
      rw [map_sub,map_add,ea,eb]
      linarith
    apply na
    apply s.2.1 a (y+b-x) lt
    change y+b ∈ bits z.2 at mb
    change x+(y+b-x) ∈ bits z.2
    simpa using mb
  exact le_antisymm (ge j i v u) (ge i j u v)

variable {S : Set (d → ℝ)}

def above (S : Set (d → ℝ)) : Set (Layer d) := Prod.fst ⁻¹' S

def atHeight (f : RootNormal.Field D) (S : Set (d → ℝ)) (h : d → ℤ) :=
  above S ∩ (move (-h) ⁻¹' valid f)

theorem move_mass (l : Limit a p ν C) (ms : MeasurableSet S)
    (nk : ‖latticeCast k‖ ≤ 1)
    (small : ∀ x ∈ S, 3 * |height (f.normal x) h| < height (f.normal x) k) :
    sigma ν p f (above S) ≤
      ((ν : Measure (State X d)).map (proj p)) (atHeight f S h) := by
  have mp := proj_meas l.iso.continuous.measurable
  have m : MeasurableSet (above S) := measurable_fst ms
  have w := m.inter (valid_meas f)
  have e : sigma ν p f (above S) =
      (((ν : Measure (State X d)).restrict (live h)).map (proj p)) (above S ∩ valid f) := by
    rw [sigma,Measure.restrict_apply m,Measure.map_apply mp w,Measure.map_apply mp w,
      Measure.restrict_apply (mp w)]
    apply measure_congr
    filter_upwards [LayerLive.all_near l f] with z u
    exact ⟨fun y => ⟨y,u y.2.2.2 k h nk (small _ y.1)⟩,And.left⟩
  have t := LayerMove.transport l (-h)
  rw [neg_neg] at t
  rw [e,t,Measure.map_apply (LayerMove.move_cont _).measurable w]
  exact Measure.map_mono Measure.restrict_le_self mp (atHeight f S h)

#print axioms move_mass

/-- At a fixed point of the boundary, translate a split layer to each of
N distinct heights in a thin strip. Each translate has to be counted
among the active sites, and they cannot overlap. -/
theorem packed (l : Limit a p ν C) (ms : MeasurableSet S)
    (nk : ‖latticeCast k‖ ≤ 1) (n : ℕ)
    (step : ∀ x ∈ S, 0 < height (f.normal x) h ∧
      3*(n:ℝ)*height (f.normal x) h < height (f.normal x) k) :
    (n:ℝ≥0∞) * sigma ν p f (above S) ≤
      ((ν : Measure (State X d)).map (proj p)) (above S) := by
  let W := fun i : Fin n => atHeight f S (i.val • h)
  let ρ := (ν : Measure (State X d)).map (proj p)
  have dis : Pairwise (Function.onFun Disjoint W) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro z hi hj
    have x := unique_height hi.2 hj.2
    simp only [map_neg,map_nsmul,neg_inj] at x
    simp only [nsmul_eq_mul] at x
    apply ne
    apply Fin.ext
    exact_mod_cast mul_right_cancel₀ (step z.1 hi.1).1.ne' x
  have meas (i : Fin n) : MeasurableSet (W i) :=
    (measurable_fst ms).inter ((LayerMove.move_cont _).measurable (valid_meas _))
  have le (i : Fin n) : sigma ν p f (above S) ≤ ρ (W i) := by
    refine move_mass l ms nk ?_
    intro x hx
    obtain ⟨pos,small⟩ := step x hx
    rw [map_nsmul,nsmul_eq_mul,abs_of_nonneg (by positivity)]
    have c : (i.val:ℝ) < n := by exact_mod_cast i.isLt
    nlinarith
  calc
    _ = ∑ _ : Fin n, sigma ν p f (above S) := by simp
    _ ≤ ∑ i, ρ (W i) := Finset.sum_le_sum fun i _ => le i
    _ = ρ (⋃ i, W i) := by rw [measure_iUnion dis meas,tsum_fintype]
    _ ≤ _ := measure_mono (iUnion_subset fun _ => inter_subset_left)

#print axioms packed

end Lattice.LayerPacking
