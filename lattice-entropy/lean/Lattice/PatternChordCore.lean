module

public import Continuum.GraphAtlas

/-! Quadratic distance to a smooth boundary along a chord. -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology InnerProductSpace
open scoped Classical InnerProductSpace
open Continuum.GraphWindow (Graph Patch Smooth foot)
namespace Lattice.PatternChord

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D : Set E}

theorem line_sub (x u : E) (a b : ℝ) :
    (x+a • u)-(x+b • u) = (a-b) • u := by
  rw [add_sub_add_left_eq_sub,sub_smul]

theorem line_dist (x u : E) (a b : ℝ) :
    dist (x+a • u) (x+b • u) = |a-b| *‖u‖ := by
  rw [dist_eq_norm,line_sub,norm_smul,Real.norm_eq_abs]

theorem param_bound {a b : ℝ} (ha : a ∈ Icc (-1) 1) (hb : b ∈ Icc (-1) 1) :
    |a-b| ≤ 2 := abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩

theorem line_dist_bound (x u : E) {a b : ℝ}
    (ha : a ∈ Icc (-1) 1) (hb : b ∈ Icc (-1) 1) :
    dist (x+a • u) (x+b • u) ≤ 2*‖u‖ := by
  rw [line_dist]
  exact mul_le_mul_of_nonneg_right (param_bound ha hb) (norm_nonneg _)

/-- A zero of the defining height in the chart lies on the boundary. -/
theorem zero_frontier (P : Patch D) {y : E} (hy : y ∈ ball P.x (8*P.r))
    (hz : P.G.g y = 0) : y ∈ frontier D := by
  rw [frontier_eq_closure_inter_closure]
  refine ⟨?_,subset_closure ?_⟩
  · rw [mem_closure_iff_nhds]
    intro V hV
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hV (isOpen_ball.mem_nhds hy))
    let w := y+(-r/2) • P.G.e
    have hw : w ∈ ball y r := by
      rw [mem_ball,dist_eq_norm]
      dsimp [w]
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,P.G.unit,mul_one,abs_of_neg (by linarith)]
      linarith
    have hm := hsub hw
    refine ⟨w,hm.1,(P.side w hm.2).mpr ?_⟩
    change P.G.g (y+(-r/2) • P.G.e) < 0
    rw [P.G.height,hz]
    linarith
  · intro h
    have hh := (P.side y hy).mp h
    linarith

variable [FiniteDimensional ℝ E]

theorem line_taylor (P : Patch D) (x u : E) (a t : ℝ)
    (ha : x+a • u ∈ ball P.x (8*P.r)) (ht : x+t • u ∈ ball P.x (8*P.r)) :
    |P.G.g (x+t • u)-P.G.g (x+a • u)-
      (t-a)*(fderiv ℝ P.G.g (x+a • u) u)| ≤ (P.K:ℝ)*(|t-a| *‖u‖)^2 := by
  have h := Continuum.GraphTaylor.quadratic P ht ha
  rw [inner_gradient_left,line_sub,map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs] at h
  exact h

theorem height_bound (P : Patch D) (x u : E) {a t : ℝ}
    (ha : a ∈ Icc (-1) 1) (ht : t ∈ Icc (-1) 1)
    (hya : x+a • u ∈ ball P.x (8*P.r))
    (hyt : x+t • u ∈ ball P.x (8*P.r)) (hzero : P.G.g (x+a • u) = 0)
    (hd : |fderiv ℝ P.G.g (x+a • u) u| ≤ 2*(P.K:ℝ)*‖u‖^2) :
    |P.G.g (x+t • u)| ≤ 8*(P.K:ℝ)*‖u‖^2 := by
  let L := fderiv ℝ P.G.g (x+a • u) u
  have h := line_taylor P x u a t hya hyt
  rw [hzero,sub_zero] at h
  have hb := param_bound ht ha
  have hv : |t-a| *‖u‖ ≤ 2*‖u‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  have hsq : (|t-a| *‖u‖)^2 ≤ (2*‖u‖)^2 := (sq_le_sq₀ (by positivity) (by positivity)).2 hv
  calc
    _ ≤ |P.G.g (x+t • u)-(t-a)*L|+|(t-a)*L| := by
      convert abs_add_le (P.G.g (x+t • u)-(t-a)*L) ((t-a)*L) using 2
      ring
    _ ≤ (P.K:ℝ)*(|t-a| *‖u‖)^2 + |t-a| *|L| := by rw [abs_mul]; exact add_le_add h le_rfl
    _ ≤ (P.K:ℝ)*(2*‖u‖)^2+2*(2*(P.K:ℝ)*‖u‖^2) :=
      add_le_add (mul_le_mul_of_nonneg_left hsq P.K.coe_nonneg)
        (mul_le_mul hb hd (abs_nonneg _) (by norm_num))
    _ = _ := by ring

theorem derivative_two_zeros (P : Patch D) (x u : E) {a b : ℝ}
    (hne : a ≠ b) (ha : a ∈ Icc (-1) 1) (hb : b ∈ Icc (-1) 1)
    (hya : x+a • u ∈ ball P.x (8*P.r)) (hyb : x+b • u ∈ ball P.x (8*P.r))
    (hz₁ : P.G.g (x+a • u) = 0) (hz₂ : P.G.g (x+b • u) = 0) :
    |fderiv ℝ P.G.g (x+a • u) u| ≤ 2*(P.K:ℝ)*‖u‖^2 := by
  have h := line_taylor P x u a b hya hyb
  rw [hz₁,hz₂,sub_self,zero_sub,abs_neg,abs_mul] at h
  have hp : 0 < |b-a| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hh : |fderiv ℝ P.G.g (x+a • u) u| ≤ (P.K:ℝ)*|b-a| *‖u‖^2 := by
    apply le_of_mul_le_mul_left (a := |b-a|) _ hp
    calc
      _ ≤ (P.K:ℝ)*(|b-a| *‖u‖)^2 := h
      _ = _ := by ring
  exact hh.trans (by
    calc
      _ ≤ (P.K:ℝ)*2*‖u‖^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (param_bound hb ha) P.K.coe_nonneg) (sq_nonneg _)
      _ = _ := by ring)

omit [FiniteDimensional ℝ E] in
theorem foot_near (P : Patch D) {y : E} {R : ℝ} (hy : dist y P.x < R)
    (hR : R+|P.G.g y| ≤ 8*P.r) : foot P.G y ∈ frontier D := by
  apply zero_frontier P _ (Continuum.GraphWindow.level P.G y)
  rw [mem_ball]
  have ht := dist_triangle (foot P.G y) y P.x
  rw [Continuum.GraphWindow.dist_foot] at ht
  linarith

/-- Two distinct boundary parameters constrain every height on the
short chord, including the extrapolated part. -/
theorem uniform (bnd : Bornology.IsBounded D) (smooth : Smooth D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x u : E, ∀ a b t : ℝ,
      a ≠ b → a ∈ Icc (-1) 1 → b ∈ Icc (-1) 1 → t ∈ Icc (-1) 1 →
      x+a • u ∈ frontier D → x+b • u ∈ frontier D →
      ∃ z ∈ frontier D, dist (x+t • u) z ≤ C*‖u‖^2 := by
  obtain ⟨S,hS⟩ := Continuum.GraphAtlas.atlas bnd smooth
  obtain ⟨C,hC,hUniform⟩ := Continuum.GraphAtlas.uniform hS
  refine ⟨8*C,by positivity,?_⟩
  intro x u a b t hne ha hb ht hz₁ hz₂
  by_cases small : C*‖u‖ ≤ 1/4
  · obtain ⟨P,_,hy,hK,hr⟩ := hUniform _ hz₁
    have hPr : 1 ≤ C*P.r := by
      have h := mul_le_mul_of_nonneg_right hr P.pos.le
      rwa [inv_mul_cancel₀ P.pos.ne'] at h
    have hsize : 4*‖u‖ ≤ P.r := by
      apply le_of_mul_le_mul_left (a := C) _ hC
      nlinarith
    have hpatch (s : ℝ) (hs : s ∈ Icc (-1) 1) :
        dist (x+s • u) P.x < P.r+2*‖u‖ := by
      linarith [dist_triangle (x+s • u) (x+a • u) P.x,
        line_dist_bound x u hs ha,mem_ball.mp hy]
    have hball (s : ℝ) (hs : s ∈ Icc (-1) 1) :
        x+s • u ∈ ball P.x (8*P.r) := by
      rw [mem_ball]
      linarith [hpatch s hs,P.pos]
    have gy := Continuum.GraphTaylor.vanish P (hball a ha) hz₁
    have gz := Continuum.GraphTaylor.vanish P (hball b hb) hz₂
    have hd := derivative_two_zeros P x u hne ha hb (hball a ha) (hball b hb) gy gz
    have hg := height_bound P x u ha ht (hball a ha) (hball t ht) gy hd
    have hg' : |P.G.g (x+t • u)| ≤ 8*C*‖u‖^2 := hg.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by norm_num)) (sq_nonneg _))
    have hn : 8*C*‖u‖^2 ≤ 2*‖u‖ := by
      nlinarith [mul_le_mul_of_nonneg_right small (norm_nonneg u)]
    refine ⟨foot P.G (x+t • u),foot_near P (hpatch t ht) ?_,?_⟩
    · linarith [hg'.trans hn,P.pos]
    · rw [dist_comm,Continuum.GraphWindow.dist_foot]
      exact hg'
  · refine ⟨x+a • u,hz₁,(line_dist_bound x u ht ha).trans ?_⟩
    have h : 1/4 ≤ C*‖u‖ := le_of_not_ge small
    nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg u)]

#print axioms uniform
end Lattice.PatternChord
