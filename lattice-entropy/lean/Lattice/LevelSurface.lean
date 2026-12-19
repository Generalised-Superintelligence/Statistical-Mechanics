module

public import Lattice.LevelSurfaceMaps

/-!
# The normal and positive angular speed on the zero-energy surface
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Topology Real InnerProductSpace
open scoped Classical ContDiff RealInnerProductSpace
open Lattice.LevelBand
namespace Lattice.LevelSurface

variable {d : Type*} [Fintype d] {f : E d → ℝ}
  {ε : ℝ} {H : (E d × ℝ) → (E d × ℝ)}

theorem vector_lower (hf : ContDiff ℝ ∞ f) (hp : Periodic f)
    (reg : ∀ x, f x = 0 → fderiv ℝ f x ≠ 0) (h : Swap f ε H) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : carrier f ε,
      c ≤ ‖vector H x‖ * ‖backMap (d := d)‖ := by
  obtain ⟨c,hc,lo⟩ := LevelTaylor.regular_lower hf hp reg
  refine ⟨c,hc,fun x => ?_⟩
  have q := (lo (zeroPoint H x) (at_zero h x)).trans
    (norm_comp_turn (F := fderiv ℝ f (zeroPoint H x)))
  rw [vector_norm]
  exact q

theorem vector_bounded (hf : ContDiff ℝ ∞ f) (hp : Periodic f) :
    ∃ B : ℝ, ∀ x : carrier f ε, ‖vector H x‖ ≤ B := by
  obtain ⟨C,_,df,_⟩ := LevelTaylor.derivative_bounds hf hp
  refine ⟨C*‖turnMap (d := d)‖,fun x => ?_⟩
  rw [vector_norm,functional]
  exact ((fderiv ℝ f (zeroPoint H x)).opNorm_comp_le (turnMap (d := d))).trans
    (mul_le_mul_of_nonneg_right (df _) (norm_nonneg _))

/-- The energy-frame normal is the Riesz vector of the derivative
in angular coordinates, normalized by its strictly positive speed. -/
theorem exists_surface (hf : ContDiff ℝ ∞ f) (hp : Periodic f)
    (reg : ∀ x, f x = 0 → fderiv ℝ f x ≠ 0) (h : Swap f ε H) :
    ∃ S : Continuum.SinhWindow.Surface (carrier f ε) (EuclideanSpace ℝ d),
      (∀ x y, Continuum.ThresholdBand.slope S y x =
        fderiv ℝ f (H (x.val,0)).1 (Angular.turn y)) ∧
      ∃ C : ℝ, 2 ≤ C ∧ ∀ x, (S.speed x)⁻¹ ≤ C := by
  obtain ⟨c,hc,lo⟩ := vector_lower hf hp reg h
  have pos (x : carrier f ε) : 0 < ‖vector H x‖ := by
    by_contra! e
    have q := mul_nonpos_of_nonpos_of_nonneg e (norm_nonneg (backMap (d := d)))
    linarith [lo x]
  let v := vector (f := f) (ε := ε) H
  have vm : Measurable v := (vector_continuous hf h).measurable
  have nm : Measurable (fun x => ‖v x‖⁻¹ • v x) := vm.norm.inv.smul vm
  have unit (x : carrier f ε) : ‖‖v x‖⁻¹ • v x‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (pos x).ne'
  let S : Continuum.SinhWindow.Surface (carrier f ε) (EuclideanSpace ℝ d) :=
    ⟨fun x => ‖v x‖⁻¹ • v x,nm,unit,fun x => ‖v x‖,vm.norm,pos,
      vector_bounded (H := H) (ε := ε) hf hp⟩
  refine ⟨S,fun x y => ?_,?_⟩
  · change ‖v x‖ * ⟪‖v x‖⁻¹ • v x,y⟫_ℝ = _
    rw [real_inner_smul_left,← mul_assoc,mul_inv_cancel₀ (pos x).ne',one_mul]
    exact vector_inner x y
  · let C := max 2 (‖backMap (d := d)‖/c)
    refine ⟨C,le_max_left _ _,fun x => ?_⟩
    change ‖v x‖⁻¹ ≤ C
    apply le_trans _ (le_max_right _ _)
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ (pos x) hc).mpr
    simpa only [one_mul,mul_comm ‖backMap (d := d)‖] using lo x

end Lattice.LevelSurface
