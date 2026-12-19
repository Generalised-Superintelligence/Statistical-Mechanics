module

public import Continuum.GraphWindow

/-!
# Quantitative linearization at a smooth boundary point
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory
open scoped Classical NNReal InnerProductSpace ENNReal
open Continuum.GraphWindow (Graph Smooth Patch foot)
namespace Continuum.GraphTaylor

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {U : Set E} (P : Patch U) {x y : E}

omit [FiniteDimensional ℝ E] in
theorem vanish (a : y ∈ ball P.x (8*P.r)) (h : y ∈ frontier U) : P.G.g y = 0 := by
  rw [frontier_eq_closure_inter_closure] at h
  have w : ∀ᶠ z in 𝓝 y, z ∈ ball P.x (8*P.r) := isOpen_ball.mem_nhds a
  apply le_antisymm
  · by_contra! p
    have n := P.G.continuous.continuousAt (x := y) |>.eventually (lt_mem_nhds p)
    obtain ⟨z,⟨v,t⟩,u⟩ := mem_closure_iff_nhds.mp h.1 _ (w.and n)
    exact (P.side z v |>.mp u).not_ge (le_of_lt t)
  by_contra! p
  have n := P.G.continuous.continuousAt (x := y) |>.eventually (gt_mem_nhds p)
  obtain ⟨z,⟨v,t⟩,u⟩ := mem_closure_iff_nhds.mp h.2 _ (w.and n)
  exact u ((P.side z v).mpr t)

omit [FiniteDimensional ℝ E] in
theorem center : P.G.g P.x = 0 :=
  vanish P (mem_ball_self (mul_pos (by norm_num) P.pos)) P.center

theorem quadratic (a : x ∈ ball P.x (8*P.r)) (b : y ∈ ball P.x (8*P.r)) :
    |P.G.g x - P.G.g y - ⟪gradient P.G.g y,x-y⟫_ℝ| ≤ (P.K:ℝ)*‖x-y‖^2 := by
  let V := ball P.x (8*P.r) ∩ closedBall y ‖x-y‖
  have k : Convex ℝ V := (convex_ball _ _).inter (convex_closedBall _ _)
  have o : y ∈ V := ⟨b,mem_closedBall_self (norm_nonneg _)⟩
  have q : x ∈ V := ⟨a,mem_closedBall.mpr (dist_eq_norm _ _).le⟩
  rw [inner_gradient_left,← Real.norm_eq_abs,pow_two,← mul_assoc]
  refine Convex.norm_image_sub_le_of_norm_fderiv_le' (s := V) (fun _ u => P.diff _ u.1) ?_ k o q
  intro z t
  rw [← dist_eq_norm]
  exact (P.slope.dist_le_mul _ t.1 _ b).trans (mul_le_mul_of_nonneg_left
    (mem_closedBall.mp t.2) P.K.coe_nonneg)

def normal (P : Patch U) (y : E) := ‖gradient P.G.g y‖⁻¹ • gradient P.G.g y

theorem unit (a : y ∈ ball P.x (8*P.r)) : ‖normal P y‖ = 1 := by
  have w := GraphWindow.normal_size P.G (P.diff _ a)
  rw [normal,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (by linarith)]

theorem inner (a : y ∈ ball P.x (8*P.r)) (z : E) :
    ⟪gradient P.G.g y,z⟫_ℝ = ‖gradient P.G.g y‖ * ⟪normal P y,z⟫_ℝ := by
  have w := GraphWindow.normal_size P.G (P.diff _ a)
  rw [normal,real_inner_smul_left,← mul_assoc,mul_inv_cancel₀ (by linarith),one_mul]

theorem tangent (h : y ∈ frontier U) (a : y ∈ ball P.x P.r) {C : ℝ}
    (b : (P.K:ℝ) ≤ C) (k : P.r⁻¹ ≤ C) (t : C*‖x-y‖^2 < |⟪normal P y,x-y⟫_ℝ|) :
    x ∈ U ↔ ⟪normal P y,x-y⟫_ℝ ≤ 0 := by
  have p := P.pos
  have d : y ∈ ball P.x (8*P.r) := ball_subset_ball (by linarith) a
  have w := abs_real_inner_le_norm (normal P y) (x-y)
  rw [unit P d,one_mul] at w
  have g : ‖x-y‖ < P.r := by
    by_contra! e
    have u : 1 ≤ C*‖x-y‖ :=
      (inv_mul_cancel₀ p.ne').symm.le.trans (mul_le_mul k e p.le
        ((inv_pos.mpr p).le.trans k))
    exact (t.trans_le w).not_ge (by
      rw [pow_two,← mul_assoc]
      exact le_mul_of_one_le_left (norm_nonneg _) u)
  have o : x ∈ ball P.x (8*P.r) := by
    rw [mem_ball]
    rw [← dist_eq_norm] at g
    linarith [dist_triangle x y P.x,mem_ball.mp a]
  have j := quadratic P o d
  rw [vanish P d h,sub_zero,inner P d] at j
  have f := GraphWindow.normal_size P.G (P.diff _ d)
  have v := lt_of_le_of_lt (mul_le_mul_of_nonneg_right b (sq_nonneg _)) t
  rw [P.side x o]
  rcases lt_abs.mp v with i|i
  · have q := mul_nonneg P.K.coe_nonneg (sq_nonneg ‖x-y‖)
    constructor <;> intro <;> nlinarith [(abs_le.mp j).1]
  have q := mul_nonneg P.K.coe_nonneg (sq_nonneg ‖x-y‖)
  constructor <;> intro <;> nlinarith [(abs_le.mp j).2]

end Continuum.GraphTaylor
