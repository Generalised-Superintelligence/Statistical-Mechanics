module

public import Lattice.LevelBand

/-! Local nondegeneracy of the energy-coordinate exchange. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical ContDiff
open Lattice.LevelBand
namespace Lattice.LevelBounds

variable {d : Type*} [Fintype d] {f : E d → ℝ} {ε : ℝ}
  {H : (E d × ℝ) → (E d × ℝ)}

omit [Fintype d] in
theorem band_open (hf : Continuous f) (r : ℝ) : IsOpen (band f r) :=
  (isOpen_lt (hf.comp continuous_fst).abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)

theorem maps_band (h : Swap f ε H) {p : E d × ℝ} (hp : p ∈ band f (2*ε)) :
    H p ∈ band f (2*ε) := by
  change |f p.1| < 2*ε ∧ |p.2| < 2*ε at hp
  change |f (H p).1| < 2*ε ∧ |(H p).2| < 2*ε
  rw [h.first p hp,h.second p hp]
  exact ⟨hp.2,hp.1⟩

theorem jacobian_continuousAt (h : Swap f ε H) {p : E d × ℝ}
    (hp : p ∈ band f (2*ε)) : ContinuousAt (jacobian H) p := by
  change ContinuousAt (fun p => |(fderiv ℝ H p).det|) p
  exact (ContinuousLinearMap.continuous_det.continuousAt.comp
    ((h.smooth p hp).continuousAt_fderiv (by simp))).abs

theorem derivative_inverse (h : Swap f ε H) (hf : Continuous f) {p : E d × ℝ}
    (hp : p ∈ band f (2*ε)) :
    (fderiv ℝ H (H p)).comp (fderiv ℝ H p) = ContinuousLinearMap.id ℝ (E d × ℝ) := by
  have h₁ := ((h.smooth p hp).differentiableAt (by simp)).hasFDerivAt
  have h₂ := ((h.smooth (H p) (maps_band h hp)).differentiableAt (by simp)).hasFDerivAt
  have e : H ∘ H =ᶠ[𝓝 p] id := by
    filter_upwards [(band_open hf _).mem_nhds hp] with q hq
    exact h.involutive q hq
  exact ((h₂.comp p h₁).congr_of_eventuallyEq e.symm).unique (hasFDerivAt_id p)

theorem jacobian_pos (h : Swap f ε H) (hf : Continuous f) {p : E d × ℝ}
    (hp : p ∈ band f (2*ε)) : 0 < jacobian H p := by
  have e := congrArg ContinuousLinearMap.det (derivative_inverse h hf hp)
  change ((fderiv ℝ H (H p)).toLinearMap.comp (fderiv ℝ H p).toLinearMap).det =
      (LinearMap.id : (E d × ℝ) →ₗ[ℝ] (E d × ℝ)).det at e
  rw [LinearMap.det_comp,LinearMap.det_id] at e
  exact abs_pos.mpr (by intro hz; rw [hz,mul_zero] at e; norm_num at e)

#print axioms jacobian_continuousAt
#print axioms jacobian_pos

end Lattice.LevelBounds
