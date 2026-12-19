module

public import Lattice.LevelTaylorPeriodic

/-!
# Quantitative derivative and Taylor estimates for smooth periodic bands
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped Classical ContDiff
open Lattice.Crystal Lattice.LevelBand
namespace Lattice.LevelTaylor

variable {d : Type*} [Fintype d]

theorem derivative_bounds {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) (hp : Periodic f) :
    ∃ C : ℝ, 2 ≤ C ∧ (∀ x, ‖fderiv ℝ f x‖ ≤ C) ∧
      (∀ x y, ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ C*‖y-x‖) := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hp' : ∀ x m, fderiv ℝ f (x+latticeCast m) = fderiv ℝ f x := periodic_fderiv hp
  obtain ⟨B,b,hB⟩ := bounded_periodic hfd.continuous hp'
  obtain ⟨D,c,hD⟩ := bounded_periodic (hfd.continuous_fderiv (by simp)) (periodic_fderiv hp')
  let C := max 2 (max B D)
  have bC : B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have dC : D ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,le_max_left _ _,fun x => (hB x).trans bC,fun x y => ?_⟩
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (fun u _ => hfd.differentiable (by simp) u)
      (fun u _ => (hD u).trans dC) convex_univ (mem_univ x) (mem_univ y)

/-- First- and second-order estimates with one constant, valid at all
base points and increments in the full periodic lift. -/
theorem estimates {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) (hp : Periodic f) :
    ∃ C : ℝ, 2 ≤ C ∧
      (∀ x z, |f (x+z)-f x| ≤ C*‖z‖) ∧
      (∀ x x₀ z, |f (x+z)-(f x+fderiv ℝ f x₀ z)| ≤ C*‖z‖*(‖x-x₀‖+‖z‖)) ∧
      (∀ x, ‖fderiv ℝ f x‖ ≤ C) := by
  obtain ⟨C,c,df,lip⟩ := derivative_bounds hf hp
  have cp : 0 ≤ C := by linarith
  refine ⟨C,c,?_,?_,df⟩
  · intro x z
    have e := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun u _ => hf.differentiable (by simp) u) (fun u _ => df u)
      convex_univ (mem_univ x) (mem_univ (x+z))
    simpa only [Real.norm_eq_abs,add_sub_cancel_left] using e
  · intro x x₀ z
    let V := closedBall x ‖z‖
    have cv : Convex ℝ V := convex_closedBall _ _
    have hx : x ∈ V := mem_closedBall_self (norm_nonneg _)
    have hxz : x+z ∈ V := by
      rw [show V = closedBall x ‖z‖ from rfl,mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    have estimate (y : E d) (hy : y ∈ V) :
        ‖fderiv ℝ f y - fderiv ℝ f x₀‖ ≤ C*(‖x-x₀‖+‖z‖) := by
      have b : ‖y-x‖ ≤ ‖z‖ := by
        rw [← dist_eq_norm]
        exact mem_closedBall.mp hy
      refine (lip x₀ y).trans (mul_le_mul_of_nonneg_left ?_ cp)
      have q := norm_add_le (y-x) (x-x₀)
      rw [sub_add_sub_cancel] at q
      linarith
    have e := Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
      (fun u _ => hf.differentiable (by simp) u) estimate cv hx hxz
    rw [Real.norm_eq_abs,add_sub_cancel_left,sub_sub] at e
    exact e.trans_eq (by ring)

end Lattice.LevelTaylor
