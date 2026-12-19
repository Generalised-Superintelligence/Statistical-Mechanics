module

public import Lattice.LevelBoundsCompact
public import Lattice.LevelBoundsDet

/-! Quantitative control of a smooth energy exchange along the energy axis. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical ContDiff
open Lattice.LevelBand
namespace Lattice.LevelBounds

variable {d : Type*} [Fintype d] {f : E d → ℝ} {ε : ℝ}
  {H : (E d × ℝ) → (E d × ℝ)}

theorem uniform_vertical {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : (E d × ℝ) → V} (hε : 0 < ε) (hf : Continuous f)
    (hF : ∀ p ∈ band f (2*ε), ContDiffAt ℝ 1 F p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : carrier f ε) (s : ℝ), |s| ≤ ε →
      ‖F (x.val,s) - F (x.val,0)‖ ≤ C*|s| := by
  have hK := strip_compact (ε:=ε) hf
  have hd : ContinuousOn (fderiv ℝ F) (strip f ε) := fun p hp =>
    ((hF p (strip_subset hε hp)).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hd
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro x s hs
  let K := ({x.val} ×ˢ Icc (-ε) ε)
  have k : Convex ℝ K := (convex_singleton x.val).prod (convex_Icc _ _)
  have hdiff : ∀ p ∈ K, DifferentiableAt ℝ F p := fun p hp =>
    (hF p (strip_subset hε (vertical_subset x hp))).differentiableAt (by simp)
  have hb : ∀ p ∈ K, ‖fderiv ℝ F p‖ ≤ max 0 C := fun p hp =>
    (hC p (vertical_subset x hp)).trans (le_max_right _ _)
  have h0 : (x.val,(0:ℝ)) ∈ K :=
    ⟨mem_singleton _,by rw [mem_Icc]; constructor <;> linarith⟩
  have h1 : (x.val,s) ∈ K := ⟨mem_singleton _,abs_le.mp hs⟩
  have j := k.norm_image_sub_le_of_norm_fderiv_le hdiff hb h0 h1
  simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,sub_zero,
    norm_zero,Real.norm_eq_abs,max_eq_right (abs_nonneg s)] using j

theorem uniform (h : Swap f ε H) (hf : Continuous f) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ (x : carrier f ε) (s : ℝ), |s| ≤ ε →
      ‖(H (x.val,s)).1-(H (x.val,0)).1‖ ≤ C*|s| ∧
      |jacobian H (x.val,s) - jacobian H (x.val,0)| ≤ C*|s| ∧
      1 ≤ C*jacobian H (x.val,0) ∧ jacobian H (x.val,0) ≤ C := by
  obtain ⟨A,hA,ha⟩ := uniform_vertical h.positive hf
    (F:=H) (fun p hp => (h.smooth p hp).of_le (by simp))
  obtain ⟨B,hB,hb⟩ := uniform_vertical h.positive hf
    (F:=signedJacobian H) (fun p hp => (signedJacobian_contDiffAt h hp).of_le (by simp))
  obtain ⟨J,hJ,hj⟩ := uniform_jacobian h hf
  let C := max J (max A B)
  have jC : J ≤ C := le_max_left _ _
  have aC : A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have bC : B ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,hJ.trans jC,?_⟩
  intro x s hs
  have hg := hj (x.val,0) (vertical_subset x ⟨mem_singleton _,
    by rw [mem_Icc]; constructor <;> linarith [h.positive]⟩)
  have pos : 0 ≤ jacobian H (x.val,0) := abs_nonneg _
  refine ⟨(norm_fst_le (H (x.val,s)-H (x.val,0))).trans
    ((ha x s hs).trans (mul_le_mul_of_nonneg_right aC (abs_nonneg s))),?_,
    hg.1.trans (mul_le_mul_of_nonneg_right jC pos),hg.2.trans jC⟩
  change abs (abs (signedJacobian H (x.val,s)) - abs (signedJacobian H (x.val,0))) ≤ _
  have hB' : |signedJacobian H (x.val,s)-signedJacobian H (x.val,0)| ≤ B*|s| := by
    simpa only [Real.norm_eq_abs] using hb x s hs
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans
    (hB'.trans (mul_le_mul_of_nonneg_right bC (abs_nonneg s)))

#print axioms uniform_vertical
#print axioms uniform

end Lattice.LevelBounds
