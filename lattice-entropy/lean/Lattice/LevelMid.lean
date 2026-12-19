module

public import Lattice.LevelMidGradient

/-!
# A midpoint map exchanging a geometric position and an energy coordinate
-/

@[expose] public section
noncomputable section
open Set Topology
open scoped Classical ContDiff
open Lattice.Crystal Lattice.LevelBand
namespace Lattice.LevelMid

variable {d : Type*} [Fintype d] {f : E d → ℝ}

def K (f : E d → ℝ) (p : E d × ℝ) : E d × ℝ :=
  (p.1+p.2 • gradient f p.1, f (p.1-p.2 • gradient f p.1))

theorem K_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (K f) := by
  have hg : ContDiff ℝ ∞ (fun p : E d × ℝ => gradient f p.1) := (gradient_smooth hf).comp contDiff_fst
  have hm : ContDiff ℝ ∞ (fun p : E d × ℝ => p.2 • gradient f p.1) := contDiff_snd.smul hg
  exact (contDiff_fst.add hm).prodMk (hf.comp (contDiff_fst.sub hm))

theorem K_equivariant (hf : ContDiff ℝ ∞ f) (hp : Periodic f) : Equivariant (K f) := by
  intro p m
  simp only [K,Prod.fst_add,Prod.snd_add,add_zero,gradient_periodic hf hp]
  apply Prod.ext
  · simp only [Prod.fst_add]
    abel
  · simp only [Prod.snd_add,add_zero]
    rw [show p.1 + latticeCast m - p.2 • gradient f p.1 =
      (p.1 - p.2 • gradient f p.1) + latticeCast m by abel,hp]

omit [Fintype d] in
theorem K_fixed (x : E d) (hx : f x=0) : K f (x,0)=(x,0) := by simp [K,hx]

omit [Fintype d] in
theorem K_relation (p : E d × ℝ) : (K f p).2 = f (K f (LevelBand.flip p)).1 := by simp [K,LevelBand.flip,sub_eq_add_neg]

theorem K_displacement (hf : ContDiff ℝ ∞ f) (hp : Periodic f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖(K f p).1-p.1‖ ≤ C*|p.2| := by
  obtain ⟨C,hC,hg⟩ := gradient_bound hf hp
  refine ⟨C,hC,?_⟩
  intro p
  change ‖p.1+p.2 • gradient f p.1-p.1‖ ≤ _
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (hg p.1) (abs_nonneg _)

theorem K_derivative (hf : ContDiff ℝ ∞ f) (x : E d) (p : E d × ℝ) :
    fderiv ℝ (K f) (x,0) p =
      (p.1+p.2 • gradient f x, fderiv ℝ f x (p.1-p.2 • gradient f x)) := by
  let P := ContinuousLinearMap.fst ℝ (E d) ℝ
  let T := (ContinuousLinearMap.snd ℝ (E d) ℝ).smulRight (gradient f x)
  have hg := ((gradient_smooth hf).differentiable (by simp) x).hasFDerivAt.comp
    (x,0) (hasFDerivAt_fst : HasFDerivAt Prod.fst P (x,0))
  have hs : HasFDerivAt (fun q : E d × ℝ => q.2 • gradient f q.1) T (x,0) := by
    simpa [T,Function.comp_def] using (hasFDerivAt_snd (p:=(x,0)) (𝕜:=ℝ)).smul hg
  have hp : HasFDerivAt (fun q : E d × ℝ => q.1+q.2 • gradient f q.1) (P+T) (x,0) :=
    hasFDerivAt_fst.add hs
  have hm : HasFDerivAt (fun q : E d × ℝ => q.1-q.2 • gradient f q.1) (P-T) (x,0) :=
    hasFDerivAt_fst.sub hs
  have hF : HasFDerivAt f (fderiv ℝ f x) ((fun q : E d × ℝ => q.1-q.2 • gradient f q.1) (x,0)) := by
    simpa using (hf.differentiable (by simp) x).hasFDerivAt
  have hk : HasFDerivAt (K f) ((P+T).prod ((fderiv ℝ f x).comp (P-T))) (x,0) :=
    hp.prodMk (hF.comp (x,0) hm)
  rw [hk.fderiv]
  simp [P,T]

theorem K_derivative_bijective (hf : ContDiff ℝ ∞ f) (x : E d) (regular : fderiv ℝ f x ≠ 0) :
    Function.Bijective (fderiv ℝ (K f) (x,0)) := by
  let v := gradient f x
  let F := fderiv ℝ f x
  have hF : 0 < F v := derivative_gradient_pos x regular
  have hs : Function.Surjective (fderiv ℝ (K f) (x,0)) := by
    intro q
    let r := (F q.1-q.2)/(2*F v)
    refine ⟨(q.1-r • v,r),?_⟩
    rw [K_derivative hf]
    apply Prod.ext
    · change q.1-r • v+r • v = q.1
      abel
    · change F (q.1-r • v-r • v) = q.2
      rw [map_sub,map_sub,map_smul,smul_eq_mul]
      dsimp [r]
      field_simp [hF.ne']; ring
  exact ⟨(LinearMap.injective_iff_surjective (f:=(fderiv ℝ (K f) (x,0)).toLinearMap)).mpr hs, hs⟩

theorem exists_K (hf : ContDiff ℝ ∞ f) (hp : Periodic f)
    (hreg : ∀ x, f x = 0 → fderiv ℝ f x ≠ 0) :
    ∃ H : E d × ℝ → E d × ℝ, ∃ C : ℝ, 0 ≤ C ∧ ContDiff ℝ ∞ H ∧ Equivariant H ∧
      (∀ x, f x=0 → H (x,0)=(x,0)) ∧
      (∀ p,(H p).2=f (H (flip p)).1) ∧
      (∀ x, f x=0 → Function.Bijective (fderiv ℝ H (x,0))) ∧
      (∀ p, ‖(H p).1-p.1‖ ≤ C*|p.2|) := by
  obtain ⟨C,hC,hd⟩ := K_displacement hf hp
  exact ⟨K f,C,hC,K_smooth hf,K_equivariant hf hp,K_fixed,K_relation,
    fun x hx => K_derivative_bijective hf x (hreg x hx),hd⟩

#print axioms exists_K

end Lattice.LevelMid
