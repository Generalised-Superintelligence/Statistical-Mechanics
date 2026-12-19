module

public import Lattice.LevelBand

/-!
# The periodic gradient and a uniformly bounded transverse direction
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical ContDiff BigOperators
open Lattice.Crystal Lattice.LevelBand
namespace Lattice.LevelMid

variable {d : Type*} [Fintype d] {f : E d → ℝ}

def gradient (f : E d → ℝ) (x : E d) : E d :=
  fun i => fderiv ℝ f x (Pi.single i 1)

theorem gradient_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (gradient f) := by
  apply contDiff_pi.mpr
  intro i
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem derivative_periodic (hf : ContDiff ℝ ∞ f) (hp : Periodic f) (x : E d) (m : d → ℤ) :
    fderiv ℝ f (x + latticeCast m) = fderiv ℝ f x := by
  have h := (hf.differentiable (by simp) (x+latticeCast m)).hasFDerivAt
  have hcomp := h.comp x ((hasFDerivAt_id x).add_const (latticeCast m))
  have he : (f ∘ fun y : E d => id y+latticeCast m) = f := funext (fun y => hp y m)
  rw [he,ContinuousLinearMap.comp_id] at hcomp
  exact hcomp.fderiv.symm

theorem gradient_periodic (hf : ContDiff ℝ ∞ f) (hp : Periodic f) (x : E d) (m : d → ℤ) :
    gradient f (x + latticeCast m) = gradient f x := by
  unfold gradient
  rw [derivative_periodic hf hp x m]

theorem coordinate_expansion (u : E d) : (∑ i, u i • (Pi.single i 1 : E d)) = u := by
  ext j
  simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,mul_ite]

theorem derivative_gradient_pos (x : E d) (h : fderiv ℝ f x ≠ 0) :
    0 < fderiv ℝ f x (gradient f x) := by
  have he : ∃ i, fderiv ℝ f x (Pi.single i 1) ≠ 0 := by
    by_contra! hz
    apply h
    ext u
    rw [← coordinate_expansion u,map_sum]
    simp [map_smul,hz]
  have eq : fderiv ℝ f x (gradient f x) = ∑ i, (fderiv ℝ f x (Pi.single i 1))^2 := by
    rw [← coordinate_expansion (gradient f x),map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    simp only [gradient,smul_eq_mul,pow_two]
  rw [eq]
  obtain ⟨i,hi⟩ := he
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

theorem gradient_bound (hf : ContDiff ℝ ∞ f) (hp : Periodic f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖gradient f x‖ ≤ C := by
  let Q : Set (E d) := Set.univ.pi (fun _ => Icc (0:ℝ) 1)
  have hQ : IsCompact Q := isCompact_univ_pi (fun _ => isCompact_Icc)
  have himage := hQ.bddAbove_image (gradient_smooth hf).continuous.norm.continuousOn
  obtain ⟨C,hC⟩ := himage
  refine ⟨max 0 C,le_max_left ..,?_⟩
  intro x
  let m : d → ℤ := fun i => ⌊x i⌋
  let y : E d := x-latticeCast m
  have hy : y ∈ Q := by
    intro i _
    change x i - (⌊x i⌋:ℤ) ∈ Icc (0:ℝ) 1
    exact ⟨sub_nonneg.mpr (Int.floor_le _),by linarith [Int.lt_floor_add_one (x i)]⟩
  have hx : y+latticeCast m = x := sub_add_cancel _ _
  rw [← hx,gradient_periodic hf hp]
  exact (hC (mem_image_of_mem _ hy)).trans (le_max_right ..)

end Lattice.LevelMid
