module

public import Lattice.PatternChordCore

/-! Alternating memberships force a nearby tangent contact, even when
the two boundary crossings coincide. -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology InnerProductSpace
open scoped Classical InnerProductSpace
open Continuum.GraphWindow (Graph Patch Smooth foot)
namespace Lattice.PatternChord

private theorem peak {f g : ℝ → ℝ} {a b c : ℝ}
    (hab : a < b) (hbc : b < c) (hf : Continuous f)
    (hder : ∀ s ∈ Icc a c, HasDerivAt f (g s) s)
    (h₁ : f a ≤ 0) (h₂ : 0 ≤ f b) (h₃ : f c < f b) (h₄ : f a < f b) :
    ∃ p ∈ Icc a c, ∃ q ∈ Icc a c, f p = 0 ∧ g q = 0 := by
  obtain ⟨p,hp,ep⟩ := intermediate_value_Icc hab.le hf.continuousOn
    (show 0 ∈ Icc (f a) (f b) from ⟨h₁,h₂⟩)
  have hp' : p ∈ Icc a c := ⟨hp.1,hp.2.trans hbc.le⟩
  obtain ⟨q,hq,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc a c).Nonempty from ⟨b,hab.le,hbc.le⟩) hf.continuousOn
  have hqb : f b ≤ f q := hmax ⟨hab.le,hbc.le⟩
  have ha' : a < q := by
    rcases hq.1.eq_or_lt with e | e
    · rw [← e] at hqb
      linarith
    · exact e
  have hc' : q < c := by
    rcases hq.2.eq_or_lt with e | e
    · rw [e] at hqb
      linarith
    · exact e
  exact ⟨p,hp',q,hq,ep,(hmax.isLocalMax (Icc_mem_nhds ha' hc')).hasDerivAt_eq_zero (hder q hq)⟩

theorem alternating_stationary {f g : ℝ → ℝ} {a b c : ℝ}
    (hab : a < b) (hbc : b < c) (hf : Continuous f)
    (hder : ∀ s ∈ Icc a c, HasDerivAt f (g s) s)
    (h : (f a < 0 ∧ 0 ≤ f b ∧ f c < 0) ∨ (0 ≤ f a ∧ f b < 0 ∧ 0 ≤ f c)) :
    ∃ p ∈ Icc a c, ∃ q ∈ Icc a c, f p = 0 ∧ g q = 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩
  · exact peak hab hbc hf hder h₁.le h₂ (h₃.trans_le h₂) (h₁.trans_le h₂)
  · obtain ⟨p,hp,q,hq,ep,eq⟩ := peak (f := fun s => -f s) (g := fun s => -g s)
      hab hbc hf.neg (fun s hs => (hder s hs).neg)
      (by linarith) (by linarith) (by linarith) (by linarith)
    exact ⟨p,hp,q,hq,by linarith,by linarith⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {D : Set E}

theorem frontier_near {v w : E} (hv : v ∈ D) (hw : w ∉ D) :
    ∃ z ∈ frontier D, dist v z ≤ dist v w := by
  have hn : D ≠ univ := fun h => hw (h ▸ mem_univ w)
  obtain ⟨z,hz,he⟩ := exists_mem_frontier_infDist_compl_eq_dist hv hn
  exact ⟨z,hz,he ▸ Metric.infDist_le_dist_of_mem (show w ∈ Dᶜ from hw)⟩

omit [FiniteDimensional ℝ E] in
theorem zero_derivative_bound (P : Patch D) (x u : E) {p q : ℝ}
    (hp : p ∈ Icc (-1) 1) (hq : q ∈ Icc (-1) 1)
    (hpa : x+p • u ∈ ball P.x (8*P.r)) (hqa : x+q • u ∈ ball P.x (8*P.r))
    (hzero : (fderiv ℝ P.G.g (x+q • u)) u = 0) :
    |(fderiv ℝ P.G.g (x+p • u)) u| ≤ 2*(P.K:ℝ)*‖u‖^2 := by
  let L := fderiv ℝ P.G.g (x+p • u)
  let M := fderiv ℝ P.G.g (x+q • u)
  have hs := P.slope.dist_le_mul _ hpa _ hqa
  change dist L M ≤ (P.K:ℝ)*dist (x+p • u) (x+q • u) at hs
  rw [dist_eq_norm] at hs
  have hd : ‖L-M‖ ≤ (P.K:ℝ)*(2*‖u‖) :=
    hs.trans (mul_le_mul_of_nonneg_left (line_dist_bound x u hp hq) P.K.coe_nonneg)
  have e : (L-M) u = L u := by simp [M,hzero]
  calc
    _ = ‖(L-M) u‖ := by rw [e,Real.norm_eq_abs]
    _ ≤ ‖L-M‖*‖u‖ := (L-M).le_opNorm u
    _ ≤ ((P.K:ℝ)*(2*‖u‖))*‖u‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg _)
    _ = _ := by ring

omit [FiniteDimensional ℝ E] in
theorem local_alternating (P : Patch D) (x u : E) {a b c : ℝ}
    (hab : a < b) (hbc : b < c)
    (ha : a ∈ Icc (-1) 1) (hc : c ∈ Icc (-1) 1)
    (hball : ∀ s ∈ Icc (-1:ℝ) 1, x+s • u ∈ ball P.x (8*P.r))
    (h : (x+a • u ∈ D ∧ x+b • u ∉ D ∧ x+c • u ∈ D) ∨
      (x+a • u ∉ D ∧ x+b • u ∈ D ∧ x+c • u ∉ D)) :
    ∃ p ∈ Icc (-1:ℝ) 1, P.G.g (x+p • u) = 0 ∧
      |(fderiv ℝ P.G.g (x+p • u)) u| ≤ 2*(P.K:ℝ)*‖u‖^2 := by
  let f (s : ℝ) := P.G.g (x+s • u)
  let g (s : ℝ) := (fderiv ℝ P.G.g (x+s • u)) u
  have hsub : Icc a c ⊆ Icc (-1:ℝ) 1 := fun _ hs => ⟨ha.1.trans hs.1,hs.2.trans hc.2⟩
  have hb : b ∈ Icc (-1:ℝ) 1 := hsub ⟨hab.le,hbc.le⟩
  have hF : Continuous f := P.G.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hG (s : ℝ) (hs : s ∈ Icc a c) : HasDerivAt f (g s) s := by
    have hd : HasDerivAt (fun t : ℝ => x+t • u) u s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const u).const_add x
    exact ((P.diff _ (hball s (hsub hs))).hasFDerivAt.comp_hasDerivAt s hd)
  have signs : (f a < 0 ∧ 0 ≤ f b ∧ f c < 0) ∨ (0 ≤ f a ∧ f b < 0 ∧ 0 ≤ f c) := by
    have e (s : ℝ) (hs : s ∈ Icc (-1:ℝ) 1) : x+s • u ∈ D ↔ f s < 0 :=
      P.side _ (hball s hs)
    rcases h with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩
    · exact Or.inl ⟨(e a ha).mp h₁,le_of_not_gt (fun hn => h₂ ((e b hb).mpr hn)),(e c hc).mp h₃⟩
    · exact Or.inr ⟨le_of_not_gt (fun hn => h₁ ((e a ha).mpr hn)),(e b hb).mp h₂,
        le_of_not_gt (fun hn => h₃ ((e c hc).mpr hn))⟩
  obtain ⟨p,hp,q,hq,ep,eq⟩ := alternating_stationary hab hbc hF hG signs
  exact ⟨p,hsub hp,ep,zero_derivative_bound P x u (hsub hp) (hsub hq)
    (hball p (hsub hp)) (hball q (hsub hq)) eq⟩

/-- Two alternating changes of membership along a chord force a
quadratic boundary distance. A single tangential contact counts
as two changes if the intermediate point lies on the boundary. -/
theorem uniform_alternating (bnd : Bornology.IsBounded D) (smooth : Smooth D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x u : E, ∀ a b c t : ℝ,
      a < b → b < c → a ∈ Icc (-1) 1 → b ∈ Icc (-1) 1 →
      c ∈ Icc (-1) 1 → t ∈ Icc (-1) 1 →
      ((x+a • u ∈ D ∧ x+b • u ∉ D ∧ x+c • u ∈ D) ∨
        (x+a • u ∉ D ∧ x+b • u ∈ D ∧ x+c • u ∉ D)) →
      ∃ z ∈ frontier D, dist (x+t • u) z ≤ C*‖u‖^2 := by
  obtain ⟨S,hS⟩ := Continuum.GraphAtlas.atlas bnd smooth
  obtain ⟨C,hC,hUniform⟩ := Continuum.GraphAtlas.uniform hS
  refine ⟨32*C,by positivity,?_⟩
  intro x u a b c t hab hbc ha hb hc ht h
  have anchor : ∃ s ∈ Icc (-1:ℝ) 1, ∃ z ∈ frontier D, dist (x+s • u) z ≤ 2*‖u‖ := by
    rcases h with ⟨h₁,h₂,_⟩ | ⟨h₁,h₂,_⟩
    · obtain ⟨z,hz,hed⟩ := frontier_near h₁ h₂
      exact ⟨a,ha,z,hz,hed.trans (line_dist_bound x u ha hb)⟩
    · obtain ⟨z,hz,hed⟩ := frontier_near h₂ h₁
      exact ⟨b,hb,z,hz,hed.trans (line_dist_bound x u hb ha)⟩
  obtain ⟨s,hs,z,hz,hd⟩ := anchor
  have hclose (i : ℝ) (hi : i ∈ Icc (-1:ℝ) 1) : dist (x+i • u) z ≤ 4*‖u‖ := by
    linarith [dist_triangle (x+i • u) (x+s • u) z,line_dist_bound x u hi hs]
  by_cases small : C*‖u‖ ≤ 1/8
  · obtain ⟨P,_,hy,hK,hr⟩ := hUniform _ hz
    have hPr : 1 ≤ C*P.r := by
      have h := mul_le_mul_of_nonneg_right hr P.pos.le
      rwa [inv_mul_cancel₀ P.pos.ne'] at h
    have hsize : 8*‖u‖ ≤ P.r := by
      apply le_of_mul_le_mul_left (a := C) _ hC
      nlinarith
    have hpatch (i : ℝ) (hi : i ∈ Icc (-1:ℝ) 1) :
        dist (x+i • u) P.x < P.r+4*‖u‖ := by
      linarith [dist_triangle (x+i • u) z P.x,hclose i hi,mem_ball.mp hy]
    have hball (i : ℝ) (hi : i ∈ Icc (-1:ℝ) 1) :
        x+i • u ∈ ball P.x (8*P.r) := by
      rw [mem_ball]
      linarith [hpatch i hi,P.pos]
    obtain ⟨p,hp,hzero,hder⟩ := local_alternating P x u hab hbc ha hc hball h
    have hg := height_bound P x u hp ht (hball p hp) (hball t ht) hzero hder
    have hg' : |P.G.g (x+t • u)| ≤ 8*C*‖u‖^2 := hg.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by norm_num)) (sq_nonneg _))
    have hn : 8*C*‖u‖^2 ≤ ‖u‖ := by
      nlinarith [mul_le_mul_of_nonneg_right small (norm_nonneg u)]
    refine ⟨foot P.G (x+t • u),foot_near P (hpatch t ht) ?_,?_⟩
    · linarith [hg'.trans hn,P.pos]
    · rw [dist_comm,Continuum.GraphWindow.dist_foot]
      exact hg'.trans (by nlinarith [sq_nonneg ‖u‖])
  · refine ⟨z,hz,(hclose t ht).trans ?_⟩
    have h : 1/8 ≤ C*‖u‖ := le_of_not_ge small
    nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg u)]

#print axioms uniform_alternating
end Lattice.PatternChord
