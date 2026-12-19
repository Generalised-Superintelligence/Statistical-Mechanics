module

public import Continuum.PatchGeometry
public import Continuum.SlabSize

/-!
# A uniform quadratic tangent gives the required slab error
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Metric InnerProductSpace
open scoped Classical ENNReal InnerProductSpace
open Continuum.TangentTiles (Accurate)
open Continuum.BallPartition (Local)
open Continuum.SlabSize (slab)
namespace Continuum.PatchFlatness

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {U : Set E} {r L ε : ℝ} {m N : ℕ} {S : Finset E}

variable {C : ℝ} {ν a x y : E}

def Quadratic (U : Set E) (C : ℝ) : Prop :=
  ∀ y ∈ frontier U, ∃ ν : E, ‖ν‖ = 1 ∧ ∀ x : E,
    C * ‖x-y‖^2 < |⟪ν,x-y⟫_ℝ| → (x ∈ U ↔ ⟪ν,x-y⟫_ℝ ≤ 0)

def error (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (C L r : ℝ) :=
  3 * (C * (4*L)^2) * ((2*r)^Module.finrank ℝ E * volume.real (ball (0:E) 1))

theorem positive (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (j : 0 < C) (L : ℝ) (k : 1 ≤ r) : 0 ≤ error E C L r := by
  have : 0 < r := zero_lt_one.trans_le k
  unfold error
  positivity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem boundary (x : E) (L : ℝ) (U : Set E) :
    closedBall x L ⊆ U ∨ closedBall x L ⊆ Uᶜ ∨
    ∃ y ∈ closedBall x L, y ∈ frontier U := by
  by_cases i : closedBall x L ⊆ U
  · exact .inl i
  by_cases j : closedBall x L ⊆ Uᶜ
  · exact .inr (.inl j)
  obtain ⟨a,v,f⟩ := not_subset.mp i
  obtain ⟨b,w,g⟩ := not_subset.mp j
  right; right
  rw [frontier_eq_closure_inter_closure]
  exact isPreconnected_closed_iff.mp (convex_closedBall x L).isPreconnected _ _
    isClosed_closure isClosed_closure (fun z _ => by
      by_cases p : z ∈ U
      · exact Or.inl (subset_closure p)
      exact Or.inr (subset_closure p))
    ⟨b,w,subset_closure (not_not.mp g)⟩ ⟨a,v,subset_closure f⟩

theorem inside (p : ‖ν‖ = 1) (q : 0 ≤ ε) (k : closedBall a r ⊆ U) :
    Accurate U ν a r ε := by
  refine ⟨r,∅,MeasurableSet.empty,by simp,by simpa,?_⟩
  intro ξ t _
  have w := k (show ξ+a ∈ closedBall a r by simp only [mem_closedBall,dist_eq_norm,
    add_sub_cancel_right,t])
  have u := abs_real_inner_le_norm ν ξ
  rw [p,one_mul] at u
  exact iff_of_true w (((abs_le.mp u).2).trans t)

theorem patch (p : ‖ν‖ = 1) (j : 0 < C) (l : 0 < L) (k : 1 ≤ r)
    (v : y ∈ closedBall x (2*L))
    (t : ∀ z, C * ‖z-y‖^2 < |⟪ν,z-y⟫_ℝ| → (z ∈ U ↔ ⟪ν,z-y⟫_ℝ ≤ 0))
    (g : closedBall a r ⊆ closedBall x (2*L)) :
    Accurate U ν a r (error E C L r) := by
  let s := ⟪ν,y-a⟫_ℝ
  let q := C*(4*L)^2
  refine ⟨s,slab ν s q r,SlabSize.measurable _ _ _ _,SlabSize.finite _ _ _ _,
    SlabSize.bound p (by unfold q; positivity) k s,?_⟩
  intro ξ w u
  have d : ‖ξ+a-y‖ ≤ 4*L := by
    rw [← dist_eq_norm]
    have z := mem_closedBall.mp (g (show ξ+a ∈ closedBall a r by
      simp only [mem_closedBall,dist_eq_norm,add_sub_cancel_right,w]))
    linarith [mem_closedBall.mp v,dist_triangle_right (ξ+a) y x]
  have e : ⟪ν,ξ+a-y⟫_ℝ = ⟪ν,ξ⟫_ℝ - s := by
    rw [show ξ+a-y = ξ-(y-a) by abel,inner_sub_right]
  have m : q < |⟪ν,ξ⟫_ℝ - s| := lt_of_not_ge fun b => u ⟨w,b⟩
  rw [t (ξ+a) (by rw [e]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) d 2) j.le) m),e,sub_nonpos]

theorem local_estimate [Nontrivial E] (h : Quadratic U C)
    (j : 0 < C) (l : 0 < L) (k : 1 ≤ r) : Local U L r (error E C L r) := by
  intro x
  obtain ⟨w,v⟩ := exists_ne (0:E)
  have a : ‖‖w‖⁻¹ • w‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) v
  rcases boundary x (2*L) U with i|i|⟨y,m,t⟩
  · exact ⟨_,a,fun _ g => inside a (positive E j L k) (g.trans i)⟩
  · exact ⟨_,a,fun _ g => BallPartition.outside a (positive E j L k) (fun _ u => i (g u))⟩
  obtain ⟨ν,p,b⟩ := h y t
  exact ⟨ν,p,fun _ g => patch p j l k m b g⟩

end Continuum.PatchFlatness
