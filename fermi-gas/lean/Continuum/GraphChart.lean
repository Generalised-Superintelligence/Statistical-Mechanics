module

public import Continuum.GraphTaylor

/-!
# Local parametrizations from the defining height
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory
open scoped Classical NNReal InnerProductSpace ENNReal
open Continuum.GraphWindow (Graph Smooth Patch foot)
open scoped RealInnerProductSpace
namespace Continuum.GraphChart

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {U : Set E} (P : Patch U) {x y : E}

omit [FiniteDimensional ℝ E] in
theorem separation (i : x ∈ ball P.x (8*P.r)) (j : y ∈ ball P.x (8*P.r)) :
    dist (foot P.G x) (foot P.G y) ≤ ↑(1+P.K:ℝ≥0) * dist x y := by
  have e : dist ((-P.G.g x) • P.G.e) ((-P.G.g y) • P.G.e) ≤ (P.K:ℝ) * dist x y := by
    rw [dist_eq_norm,← sub_smul,norm_smul,P.G.unit,mul_one,neg_sub_neg,← dist_eq_norm,dist_comm]
    exact P.lip.dist_le_mul _ i _ j
  rw [NNReal.coe_add,NNReal.coe_one,add_mul,one_mul]
  exact (dist_add_add_le _ _ _ _).trans (add_le_add le_rfl e)

omit [FiniteDimensional ℝ E] in
theorem parametrize (u : y ∈ frontier U) (a : y ∈ ball P.x P.r) :
    ∃ v : (ℝ ∙ P.G.e)ᗮ, ‖v‖ ≤ 2*P.r ∧ foot P.G (P.x+(v:E)) = y := by
  let z := y-P.x
  let t := ⟪P.G.e,z⟫_ℝ
  let v := z + (-t) • P.G.e
  have i : v ∈ (ℝ ∙ P.G.e)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [v,t,inner_add_right,real_inner_smul_right,P.G.unit]
  refine ⟨⟨v,i⟩,?_,?_⟩
  · change ‖v‖ ≤ 2*P.r
    have k : ‖z‖ < P.r := by simpa only [z,mem_ball,dist_eq_norm] using a
    have h : |t| ≤ ‖z‖ := by simpa only [P.G.unit,one_mul] using abs_real_inner_le_norm P.G.e z
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_neg,Real.norm_eq_abs,P.G.unit,mul_one]
    linarith
  change foot P.G (P.x+v) = y
  have h : P.x+v = y+(-t) • P.G.e := by unfold v z; abel
  rw [h,GraphWindow.foot_shift,foot,GraphTaylor.vanish P
    (ball_subset_ball (by linarith [P.pos]) a) u,neg_zero,zero_smul,add_zero]

theorem chart {n : ℕ} (d : Module.finrank ℝ E = n+1) :
    PatchCover.Chart n (frontier U ∩ ball P.x P.r) := by
  let : Fact (Module.finrank ℝ E = n+1) := ⟨d⟩
  have e : P.G.e ≠ 0 := norm_ne_zero_iff.mp (P.G.unit.trans_ne one_ne_zero)
  let H := (ℝ ∙ P.G.e)ᗮ
  have k : Module.finrank ℝ (Fin n → ℝ) = Module.finrank ℝ H :=
    (Module.finrank_fin_fun ℝ).trans
      (Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) e).symm
  let L := (LinearEquiv.ofFinrankEq (Fin n → ℝ) H k).toContinuousLinearEquiv
  let X := L.symm '' closedBall (0:H) (2*P.r)
  have b (v) (t : v ∈ X) : P.x+(L v:E) ∈ ball P.x (8*P.r) := by
    obtain ⟨w,h,rfl⟩ := t
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,L.apply_symm_apply]
    rw [mem_closedBall,dist_zero_right] at h
    exact lt_of_le_of_lt h (by linarith [P.pos])
  have l := L.toContinuousLinearMap.lipschitzWith
  refine ⟨X,fun v => foot P.G (P.x+(L v:E)),(1+P.K)*‖L.toContinuousLinearMap‖₊,
    ((isCompact_closedBall _ _).image L.symm.continuous).isBounded,?_,?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun v i w j => (separation P (b _ i) (b _ j)).trans ?_
    rw [dist_add_left,NNReal.coe_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (l.dist_le_mul v w) (by positivity)
  rintro y ⟨i,j⟩
  obtain ⟨v,t,g⟩ := parametrize P i j
  refine ⟨L.symm v,⟨v,by rw [mem_closedBall,dist_zero_right]; exact t,rfl⟩,?_⟩
  change foot P.G (P.x + (L (L.symm v):E)) = y
  rw [L.apply_symm_apply]
  exact g

theorem charts (h : Smooth U) {n : ℕ} (d : Module.finrank ℝ E = n+1) :
    PatchCover.Local n (frontier U) := by
  intro x a
  obtain ⟨Q,rfl⟩ := GraphWindow.patch h a
  exact ⟨_,isOpen_ball,mem_ball_self Q.pos,chart Q d⟩

end Continuum.GraphChart
