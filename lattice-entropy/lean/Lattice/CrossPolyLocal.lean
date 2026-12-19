module

public import Lattice.CrossPolyArea

/-!
# A regular-open set meeting one possible boundary plane in a ball

The two strict halves are connected. Avoidance of the frontier makes
membership constant on each half, and regular openness resolves the
plane itself.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory InnerProductSpace
open scoped Classical Pointwise InnerProductSpace
open Continuum.GraphWindow (Graph foot)
open Lattice.SamplingPoly
namespace Lattice.CrossPoly

variable {d : Type*} [Fintype d]

omit [Fintype d] in
private theorem no_frontier_constant {S B : Set (E d)} (op : IsOpen S)
    (pre : IsPreconnected B) (no : Disjoint B (frontier S)) :
    B ⊆ S ∨ B ⊆ Sᶜ := by
  by_cases h : (B ∩ S).Nonempty
  · left
    have dis : Disjoint S (closure S)ᶜ :=
      disjoint_left.mpr fun _ hx hy => hy (subset_closure hx)
    apply pre.subset_left_of_subset_union op isClosed_closure.isOpen_compl dis _ h
    intro x hx
    by_cases hc : x ∈ closure S
    · left
      rw [closure_eq_interior_union_frontier,op.interior_eq] at hc
      exact hc.resolve_right (disjoint_left.mp no hx)
    · exact Or.inr hc
  · right
    intro x hx hs
    exact h ⟨x,hx,hs⟩

theorem near_sides {ν : E d} (hν : ‖ν‖ = 1) {x o : E d} {r s e : ℝ}
    (hx : x ∈ ball o r) (heq : ⟪ν,x⟫_ℝ = s) (he : 0 < e) :
    (∃ y ∈ ball o r, dist y x < e ∧ ⟪ν,y⟫_ℝ < s) ∧
    (∃ y ∈ ball o r, dist y x < e ∧ s < ⟪ν,y⟫_ℝ) := by
  have hr := sub_pos.mpr (mem_ball.mp hx)
  let t := min e (r-dist x o)/2
  have ht : 0 < t := div_pos (lt_min he hr) (by norm_num)
  have ht₁ : t < e := by
    dsimp [t]
    linarith [min_le_left e (r-dist x o)]
  have ht₂ : t < r-dist x o := by
    dsimp [t]
    linarith [min_le_right e (r-dist x o)]
  have hdist₁ : dist (x-t • ν) x = t := by
    rw [dist_eq_norm,show x-t • ν-x = -(t • ν) by abel,norm_neg,norm_smul_of_nonneg ht.le,
      hν,mul_one]
  have hdist₂ : dist (x+t • ν) x = t := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg ht.le,hν,mul_one]
  have hball₁ : x-t • ν ∈ ball o r := by
    rw [mem_ball]
    linarith [dist_triangle (x-t • ν) x o]
  have hball₂ : x+t • ν ∈ ball o r := by
    rw [mem_ball]
    linarith [dist_triangle (x+t • ν) x o]
  refine ⟨⟨x-t • ν,hball₁,by rw [hdist₁]; exact ht₁,?_⟩,
    ⟨x+t • ν,hball₂,by rw [hdist₂]; exact ht₁,?_⟩⟩
  · rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hν,heq]
    linarith
  · rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hν,heq]
    linarith

/-- Strengthened local classification: both nontrivial cases specify
the actual oriented side, including exclusion of the boundary plane. -/
theorem local_shape {U : Set (E d)} (op : IsOpen U) (regular : interior (closure U) = U)
    {ν : E d} (hν : ‖ν‖ = 1) {s : ℝ} {o : E d} {r : ℝ}
    (only : ∀ x ∈ ball o r, x ∈ frontier U → ⟪ν,x⟫_ℝ = s) :
    (∀ x ∈ ball o r, x ∈ U ↔ ⟪ν,x⟫_ℝ < s) ∨
    (∀ x ∈ ball o r, x ∈ U ↔ s < ⟪ν,x⟫_ℝ) ∨
    ball o r ⊆ U ∨ ball o r ⊆ Uᶜ := by
  let B := ball o r
  let low : Set (E d) := B ∩ {x | ⟪ν,x⟫_ℝ < s}
  let high : Set (E d) := B ∩ {x | s < ⟪ν,x⟫_ℝ}
  have cv : Convex ℝ B := convex_ball _ _
  have clo : Convex ℝ low := cv.inter ((convex_Iio s).linear_preimage
    (innerSL ℝ ν).toLinearMap)
  have chi : Convex ℝ high := cv.inter ((convex_Ioi s).linear_preimage
    (innerSL ℝ ν).toLinearMap)
  have hlo := no_frontier_constant op clo.isPreconnected (by
    rw [disjoint_left]
    intro x hx hfront
    exact hx.2.ne (only x hx.1 hfront))
  have hhi := no_frontier_constant op chi.isPreconnected (by
    rw [disjoint_left]
    intro x hx hfront
    exact hx.2.ne (only x hx.1 hfront).symm)
  have hplane_mem (x : E d) (hx : x ∈ B) (heq : ⟪ν,x⟫_ℝ = s)
      (hlo : low ⊆ U) (hhi : high ⊆ U) : x ∈ U := by
    have hall : B ⊆ closure U := by
      intro z hz
      rcases lt_trichotomy (⟪ν,z⟫_ℝ) s with hlt|he|hgt
      · exact subset_closure (hlo ⟨hz,hlt⟩)
      · apply Metric.mem_closure_iff.mpr
        intro e he'
        obtain ⟨⟨y,hy,hd,hl⟩,_⟩ := near_sides hν hz he he'
        exact ⟨y,hlo ⟨hy,hl⟩,by rwa [dist_comm] at hd⟩
      · exact subset_closure (hhi ⟨hz,hgt⟩)
    rw [← regular]
    exact interior_maximal hall isOpen_ball hx
  have hplane_out_lo (x : E d) (hx : x ∈ B) (heq : ⟪ν,x⟫_ℝ = s)
      (hlo : low ⊆ Uᶜ) : x ∉ U := by
    intro hm
    obtain ⟨e,he,sub⟩ := Metric.isOpen_iff.mp op x hm
    obtain ⟨⟨y,hy,hd,hl⟩,_⟩ := near_sides hν hx heq he
    exact (hlo ⟨hy,hl⟩) (sub hd)
  have hplane_out_hi (x : E d) (hx : x ∈ B) (heq : ⟪ν,x⟫_ℝ = s)
      (hhi : high ⊆ Uᶜ) : x ∉ U := by
    intro hm
    obtain ⟨e,he,sub⟩ := Metric.isOpen_iff.mp op x hm
    obtain ⟨_,⟨y,hy,hd,hl⟩⟩ := near_sides hν hx heq he
    exact (hhi ⟨hy,hl⟩) (sub hd)
  rcases hlo with hlow|hlow <;> rcases hhi with hhigh|hhigh
  · right; right; left
    intro x hx
    rcases lt_trichotomy (⟪ν,x⟫_ℝ) s with hl|he|hh
    · exact hlow ⟨hx,hl⟩
    · exact hplane_mem x hx he hlow hhigh
    · exact hhigh ⟨hx,hh⟩
  · left
    intro x hx
    rcases lt_trichotomy (⟪ν,x⟫_ℝ) s with hl|he|hh
    · exact ⟨fun _ => hl,fun _ => hlow ⟨hx,hl⟩⟩
    · exact ⟨fun hin => (hplane_out_hi x hx he hhigh hin).elim,fun hl => (hl.ne he).elim⟩
    · exact ⟨fun hin => (hhigh ⟨hx,hh⟩ hin).elim,fun hl => (lt_asymm hl hh).elim⟩
  · right; left
    intro x hx
    rcases lt_trichotomy (⟪ν,x⟫_ℝ) s with hl|he|hh
    · exact ⟨fun hin => (hlow ⟨hx,hl⟩ hin).elim,fun hh => (lt_asymm hl hh).elim⟩
    · exact ⟨fun hin => (hplane_out_lo x hx he hlow hin).elim,fun hh => (hh.ne he.symm).elim⟩
    · exact ⟨fun _ => hh,fun _ => hhigh ⟨hx,hh⟩⟩
  · right; right; right
    intro x hx
    rcases lt_trichotomy (⟪ν,x⟫_ℝ) s with hl|he|hh
    · exact hlow ⟨hx,hl⟩
    · exact hplane_out_lo x hx he hlow
    · exact hhigh ⟨hx,hh⟩

variable {U : Set (E d)} (C : Cover U)

def agrees (i : Orientation C) (x : E d) (r : ℝ) : Prop :=
  ∀ w ∈ ball x r, w ∈ U ↔ (graph C i).g w < 0

theorem agrees_local (i : Orientation C) {x p : E d} {r : ℝ}
    (h : agrees C i x r) (hp : p ∈ ball x r) : p ∈ localBelow U (graph C i) := by
  refine ⟨r-dist p x,sub_pos.mpr (mem_ball.mp hp),fun y hy => h y ?_⟩
  rw [mem_ball] at hy ⊢
  linarith [dist_triangle y p x]

theorem nonconstant_shape (op : IsOpen U) (regular : interior (closure U) = U)
    {f : Face d} (hf : f ∈ C.F) {x a b : E d} {r : ℝ}
    (ha : a ∈ ball x r) (hb : b ∈ ball x r) (aU : a ∈ U) (bU : b ∉ U)
    (only : ∀ w ∈ ball x r, w ∈ frontier U → w ∈ hyperplane f) :
    ∃ i : Orientation C, i.1.val = f ∧ agrees C i x r := by
  rcases local_shape op regular (C.unit f hf) only with h|h|h|h
  · let i : Orientation C := (⟨f,hf⟩,true)
    refine ⟨i,rfl,fun w hw => ?_⟩
    rw [graph_height]
    simpa only [sign,i,ite_true,one_mul,sub_lt_zero] using h w hw
  · let i : Orientation C := (⟨f,hf⟩,false)
    refine ⟨i,rfl,fun w hw => ?_⟩
    rw [graph_height]
    simp only [sign,i,Bool.false_eq_true,ite_false,neg_one_mul,neg_lt_zero,sub_pos]
    exact h w hw
  · exact (bU (h hb)).elim
  · exact (h ha aU).elim

/-- A local oriented face fixes the side on every surrounding ball
meeting no other possible frontier plane. -/
theorem shape_from_face (op : IsOpen U) (regular : interior (closure U) = U)
    (i : Orientation C) {p x : E d} {r : ℝ} (hp : p ∈ face C i) (hb : p ∈ ball x r)
    (only : ∀ w ∈ ball x r, w ∈ frontier U → w ∈ hyperplane i.1.val) :
    agrees C i x r := by
  let ν := normal C i
  let s := level C i
  have hz : ⟪ν,p⟫_ℝ = s := sub_eq_zero.mp hp.1
  have o : ∀ w ∈ ball x r, w ∈ frontier U → ⟪ν,w⟫_ℝ = s :=
    fun w hw hfr => sub_eq_zero.mp ((graph_zero_iff C i w).mpr (only w hw hfr))
  obtain ⟨e,he,hs⟩ := hp.2.2
  have outside : p ∉ U := fun h =>
    (lt_irrefl (0:ℝ)) (hp.1 ▸ (hs p (mem_ball_self he)).mp h)
  obtain ⟨⟨y,hy,hd,hl⟩,_⟩ := near_sides (normal_unit C i) hb hz he
  have inside : y ∈ U := (hs y hd).mpr (sub_lt_zero.mpr hl)
  rcases local_shape op regular (normal_unit C i) o with h|h|h|h
  · intro w hw
    exact (h w hw).trans sub_lt_zero.symm
  · exact (lt_asymm hl ((h y hy).mp inside)).elim
  · exact (outside (h hb)).elim
  · exact (h hy inside).elim

end Lattice.CrossPoly
#print axioms Lattice.CrossPoly.local_shape
#print axioms Lattice.CrossPoly.shape_from_face
