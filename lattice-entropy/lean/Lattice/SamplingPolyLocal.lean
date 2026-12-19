module

public import Lattice.SamplingPolyEdges

@[expose] public section

noncomputable section
open Set Filter Topology Metric MeasureTheory InnerProductSpace
open scoped Classical InnerProductSpace Pointwise

namespace Lattice.SamplingPoly

variable {d : Type*} [Fintype d]

/-- A flat boundary can be covered without duplicate affine planes. -/
theorem FlatBoundary.distinct_cover {S : Set (E d)} (flat : FlatBoundary S) :
    ∃ F : Finset (E d × ℝ), (∀ f ∈ F, ‖f.1‖ = 1) ∧
      (∀ x ∈ frontier S, ∃ f ∈ F, x ∈ hyperplane f) ∧
      ∀ f ∈ F, ∀ g ∈ F, f ≠ g → hyperplane f ≠ hyperplane g := by
  obtain ⟨F,hF,H⟩ := flat
  let G := F.image hyperplane
  have hex (P : G) : ∃ f ∈ F, hyperplane f = P.val := by
    exact Finset.mem_image.mp P.property
  choose f hf hplane using hex
  let J := G.attach.image f
  refine ⟨J,?_,?_,?_⟩
  · intro g hg
    obtain ⟨P,_,rfl⟩ := Finset.mem_image.mp hg
    exact hF _ (hf P)
  · intro x hx
    obtain ⟨g,hg,hx⟩ := H x hx
    let P : G := ⟨hyperplane g,Finset.mem_image.mpr ⟨g,hg,rfl⟩⟩
    refine ⟨f P, Finset.mem_image.mpr ⟨P,Finset.mem_attach _ _,rfl⟩,?_⟩
    rw [hplane P]
    exact hx
  · intro g hg k hk hne e
    obtain ⟨P,_,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨Q,_,rfl⟩ := Finset.mem_image.mp hk
    rw [hplane P,hplane Q] at e
    exact hne (congrArg f (Subtype.ext e))

omit [Fintype d] in
private theorem no_frontier_constant {S U : Set (E d)} (op : IsOpen S)
    (pre : IsPreconnected U) (no : Disjoint U (frontier S)) :
    U ⊆ S ∨ ∀ x ∈ U, x ∉ S := by
  by_cases h : (U ∩ S).Nonempty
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

private theorem near_both_sides {ν : E d} (hν : ‖ν‖ = 1) {x o : E d} {r s e : ℝ}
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

set_option maxHeartbeats 1000000 in
/-- In a ball meeting only one possible boundary plane, an open regular
set gives either one strict halfspace, the whole ball or the empty ball.
Both the inside and the outside are consequently convex there. -/
theorem local_convex {S : Set (E d)} (op : IsOpen S) (regular : interior (closure S) = S)
    {ν : E d} (hν : ‖ν‖ = 1) {s : ℝ} {o : E d} {r : ℝ}
    (only : ∀ x ∈ ball o r, x ∈ frontier S → ⟪ν,x⟫_ℝ = s) :
    Convex ℝ (ball o r ∩ S) ∧ Convex ℝ (ball o r ∩ Sᶜ) := by
  let U := ball o r
  let low : Set (E d) := U ∩ {x | ⟪ν,x⟫_ℝ < s}
  let high : Set (E d) := U ∩ {x | s < ⟪ν,x⟫_ℝ}
  have cv : Convex ℝ U := convex_ball _ _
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
  have hplane_mem (x : E d) (hx : x ∈ U) (heq : ⟪ν,x⟫_ℝ = s)
      (hlo : low ⊆ S) (hhi : high ⊆ S) : x ∈ S := by
    have hall : U ⊆ closure S := by
      intro z hz
      rcases lt_trichotomy (⟪ν,z⟫_ℝ) s with hlt|he|hgt
      · exact subset_closure (hlo ⟨hz,hlt⟩)
      · apply Metric.mem_closure_iff.mpr
        intro e he'
        obtain ⟨⟨y,hy,hd,hl⟩,_⟩ := near_both_sides hν hz he he'
        exact ⟨y,hlo ⟨hy,hl⟩,by rwa [dist_comm] at hd⟩
      · exact subset_closure (hhi ⟨hz,hgt⟩)
    rw [← regular]
    exact interior_maximal hall isOpen_ball hx
  have hplane_out_lo (x : E d) (hx : x ∈ U) (heq : ⟪ν,x⟫_ℝ = s)
      (hlo : ∀ y ∈ low, y ∉ S) : x ∉ S := by
    intro hm
    obtain ⟨e,he,sub⟩ := Metric.isOpen_iff.mp op x hm
    obtain ⟨⟨y,hy,hd,hl⟩,_⟩ := near_both_sides hν hx heq he
    exact hlo y ⟨hy,hl⟩ (sub hd)
  have hplane_out_hi (x : E d) (hx : x ∈ U) (heq : ⟪ν,x⟫_ℝ = s)
      (hhi : ∀ y ∈ high, y ∉ S) : x ∉ S := by
    intro hm
    obtain ⟨e,he,sub⟩ := Metric.isOpen_iff.mp op x hm
    obtain ⟨_,⟨y,hy,hd,hl⟩⟩ := near_both_sides hν hx heq he
    exact hhi y ⟨hy,hl⟩ (sub hd)
  have cvlo : Convex ℝ (U ∩ {x | ⟪ν,x⟫_ℝ ≤ s}) :=
    cv.inter ((convex_Iic s).linear_preimage (innerSL ℝ ν).toLinearMap)
  have cvhi : Convex ℝ (U ∩ {x | s ≤ ⟪ν,x⟫_ℝ}) :=
    cv.inter ((convex_Ici s).linear_preimage (innerSL ℝ ν).toLinearMap)
  change Convex ℝ (U ∩ S) ∧ Convex ℝ (U ∩ Sᶜ)
  rcases hlo with hlow|hlow <;> rcases hhi with hhigh|hhigh
  · have hsub : U ⊆ S := by
      intro x hx
      rcases lt_trichotomy (⟪ν,x⟫_ℝ) s with hl|he|hh
      · exact hlow ⟨hx,hl⟩
      · exact hplane_mem x hx he hlow hhigh
      · exact hhigh ⟨hx,hh⟩
    have hempty : U ∩ Sᶜ = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun _ hx => hx.2 (hsub hx.1))
    rw [inter_eq_left.mpr hsub,hempty]
    exact ⟨cv,convex_empty (𝕜 := ℝ)⟩
  · have hm (x : E d) (hx : x ∈ U) : x ∈ S ↔ ⟪ν,x⟫_ℝ < s := by
      rcases lt_trichotomy (⟪ν,x⟫_ℝ) s with hl|he|hh
      · exact ⟨fun _ => hl,fun _ => hlow ⟨hx,hl⟩⟩
      · exact ⟨fun hin => (hplane_out_hi x hx he hhigh hin).elim,fun hl => (hl.ne he).elim⟩
      · exact ⟨fun hin => (hhigh x ⟨hx,hh⟩ hin).elim, fun hl => (lt_asymm hl hh).elim⟩
    have eq₁ : U ∩ S = low := by
      ext x
      exact ⟨fun h => ⟨h.1,(hm x h.1).mp h.2⟩,fun h => ⟨h.1,(hm x h.1).mpr h.2⟩⟩
    have eq₂ : U ∩ Sᶜ = U ∩ {x | s ≤ ⟪ν,x⟫_ℝ} := by
      ext x
      exact ⟨fun h => ⟨h.1,le_of_not_gt fun hl => h.2 ((hm x h.1).mpr hl)⟩,
        fun h => ⟨h.1,fun hin => (not_lt_of_ge h.2) ((hm x h.1).mp hin)⟩⟩
    rw [eq₁,eq₂]
    exact ⟨clo,cvhi⟩
  · have hm (x : E d) (hx : x ∈ U) : x ∈ S ↔ s < ⟪ν,x⟫_ℝ := by
      rcases lt_trichotomy (⟪ν,x⟫_ℝ) s with hl|he|hh
      · exact ⟨fun hin => (hlow x ⟨hx,hl⟩ hin).elim,fun hh => (lt_asymm hl hh).elim⟩
      · exact ⟨fun hin => (hplane_out_lo x hx he hlow hin).elim,fun hh => (hh.ne he.symm).elim⟩
      · exact ⟨fun _ => hh,fun _ => hhigh ⟨hx,hh⟩⟩
    have eq₁ : U ∩ S = high := by
      ext x
      exact ⟨fun h => ⟨h.1,(hm x h.1).mp h.2⟩,fun h => ⟨h.1,(hm x h.1).mpr h.2⟩⟩
    have eq₂ : U ∩ Sᶜ = U ∩ {x | ⟪ν,x⟫_ℝ ≤ s} := by
      ext x
      exact ⟨fun h => ⟨h.1,le_of_not_gt fun hl => h.2 ((hm x h.1).mpr hl)⟩,
        fun h => ⟨h.1,fun hin => (not_lt_of_ge h.2) ((hm x h.1).mp hin)⟩⟩
    rw [eq₁,eq₂]
    exact ⟨chi,cvlo⟩
  · have hsub : U ⊆ Sᶜ := by
      intro x hx
      rcases lt_trichotomy (⟪ν,x⟫_ℝ) s with hl|he|hh
      · exact hlow x ⟨hx,hl⟩
      · exact hplane_out_lo x hx he hlow
      · exact hhigh x ⟨hx,hh⟩
    have hempty : U ∩ S = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun _ hx => hsub hx.1 hx.2)
    rw [inter_eq_left.mpr hsub,hempty]
    exact ⟨convex_empty (𝕜 := ℝ),cv⟩

/-- Two successive opposite transitions along one segment see two distinct
boundary planes within the radius of that segment. -/
theorem alternating_near_two {S : Set (E d)} (op : IsOpen S)
    (regular : interior (closure S) = S)
    {F : Finset (E d × ℝ)} (hF : ∀ f ∈ F, ‖f.1‖ = 1)
    (cover : ∀ x ∈ frontier S, ∃ f ∈ F, x ∈ hyperplane f)
    {x y z : E d} {r t : ℝ} (hr : 0 < r) (hy : y ∈ ball x r)
    (hz : z ∈ ball x r) (ht : t ∈ Icc (0:ℝ) 1) (hmid : y = x+t • (z-x))
    (alt : (x ∈ S ∧ y ∉ S ∧ z ∈ S) ∨ (x ∉ S ∧ y ∈ S ∧ z ∉ S)) :
    ∃ f ∈ F, ∃ g ∈ F, f ≠ g ∧
      |⟪f.1,x⟫_ℝ-f.2| ≤ r ∧ |⟪g.1,x⟫_ℝ-g.2| ≤ r := by
  have hnear (w : E d) (hw : w ∈ ball x r) (hf : w ∈ frontier S) :
      ∃ f ∈ F, |⟪f.1,x⟫_ℝ-f.2| ≤ r ∧ w ∈ hyperplane f := by
    obtain ⟨f,hf,hp⟩ := cover w hf
    refine ⟨f,hf,?_,hp⟩
    change ⟪f.1,w⟫_ℝ = f.2 at hp
    rw [← hp,← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (by
      rw [hF f hf,one_mul,← dist_eq_norm,dist_comm]; exact (mem_ball.mp hw).le)
  have alt_no (cv : Convex ℝ (ball x r ∩ S))
      (cv' : Convex ℝ (ball x r ∩ Sᶜ)) : False := by
    rcases alt with ⟨hx,hyout,hzin⟩|⟨hx,hyin,hzout⟩
    · have hm := cv.add_smul_mem (show x ∈ ball x r ∩ S from ⟨mem_ball_self hr,hx⟩)
          (show x+(z-x) ∈ ball x r ∩ S from by simpa only [add_sub_cancel] using
            (show z ∈ ball x r ∩ S from ⟨hz,hzin⟩)) ht
      rw [← hmid] at hm
      exact hyout hm.2
    · have hm := cv'.add_smul_mem (show x ∈ ball x r ∩ Sᶜ from ⟨mem_ball_self hr,hx⟩)
          (show x+(z-x) ∈ ball x r ∩ Sᶜ from by simpa only [add_sub_cancel] using
            (show z ∈ ball x r ∩ Sᶜ from ⟨hz,hzout⟩)) ht
      rw [← hmid] at hm
      exact hm.2 hyin
  let P (f : E d × ℝ) := f ∈ F ∧ |⟪f.1,x⟫_ℝ-f.2| ≤ r
  by_cases hex : ∃ f, P f
  · obtain ⟨f,hf,hfn⟩ := hex
    by_cases hother : ∃ g, P g ∧ f ≠ g
    · obtain ⟨g,⟨hg,hgn⟩,hne⟩ := hother
      exact ⟨f,hf,g,hg,hne,hfn,hgn⟩
    · have hsingle : ∀ w ∈ ball x r, w ∈ frontier S → ⟪f.1,w⟫_ℝ = f.2 := by
        intro w hw hfront
        obtain ⟨g,hg,hgn,hwp⟩ := hnear w hw hfront
        have eq : f = g := by
          by_contra hne
          exact hother ⟨g,⟨hg,hgn⟩,hne⟩
        rw [eq]
        exact hwp
      obtain ⟨cv,cv'⟩ := local_convex op regular (hF f hf) hsingle
      exact (alt_no cv cv').elim
  · have dis : Disjoint (ball x r) (frontier S) := by
      rw [disjoint_left]
      intro w hw hfront
      obtain ⟨f,hf,hfn,_⟩ := hnear w hw hfront
      exact hex ⟨f,hf,hfn⟩
    rcases no_frontier_constant op (convex_ball x r).isPreconnected dis with h|h
    · rcases alt with ⟨_,ha,_⟩|⟨ha,_,_⟩
      · exact (ha (h hy)).elim
      · exact (ha (h (mem_ball_self hr))).elim
    · rcases alt with ⟨ha,_,_⟩|⟨_,ha,_⟩
      · exact (h x (mem_ball_self hr) ha).elim
      · exact (h y hy ha).elim

#print axioms local_convex
#print axioms alternating_near_two

end Lattice.SamplingPoly
