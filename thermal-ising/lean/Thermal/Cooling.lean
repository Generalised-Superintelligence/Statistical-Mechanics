module

public import Thermal.RootLimit
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Temperature regularity at zero

Convert a smooth displacement z in inverse temperature to physical
exchange. The right derivative at zero is zero. Its continuity uses
both z → 0 and β z' → 0.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open Thermal.RootLimit
namespace Thermal.Cooling

def curve (J d : ℝ) (z : ℝ → ℝ) (T : ℝ) := J + T * z T⁻¹ / d
def speed (d : ℝ) (z v : ℝ → ℝ) (T : ℝ) :=
  if T = 0 then 0 else (z T⁻¹ - T⁻¹ * v T⁻¹) / d

variable {a B C T : ℝ} {z v : ℝ → ℝ}

theorem decay (pa : 0 < a) (bound : ∀ β ∈ Ioi B, |z β| ≤ C * Real.exp (-(a * β))) :
    Tendsto z atTop (𝓝 0) ∧ Tendsto (fun β => β * z β) atTop (𝓝 0) := by
  have go : Tendsto (fun β : ℝ => a*β) atTop atTop := tendsto_id.const_mul_atTop pa
  constructor
  · refine squeeze_zero_norm' (a := fun β => C * Real.exp (-(a * β))) ?_ ?_
    · filter_upwards [eventually_gt_atTop B] with β hb
      exact (show ‖z β‖ ≤ C * Real.exp (-(a * β)) by rw [Real.norm_eq_abs]; exact bound β hb)
    · simpa only [mul_zero,Function.comp_def] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp go).const_mul C
  · have decay₁ : Tendsto (fun β => C/a * ((a*β) * Real.exp (-(a*β)))) atTop (𝓝 0) := by
      simpa only [pow_one,mul_zero,Function.comp_def] using
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp go).const_mul (C/a)
    refine squeeze_zero_norm' ?_ decay₁
    filter_upwards [eventually_gt_atTop B,eventually_gt_atTop 0] with β hb pos
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos pos]
    refine (mul_le_mul_of_nonneg_left (bound β hb) pos.le).trans_eq ?_
    field_simp

theorem at_zero (J d : ℝ) (z : ℝ → ℝ) : curve J d z 0 = J := by simp [curve]

theorem derivative_zero (J d : ℝ) (hz : Tendsto z atTop (𝓝 0)) (r : ℝ) :
    HasDerivWithinAt (curve J d z) 0 (Ico 0 r) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope,Ico_sdiff_left]
  have u : Tendsto (fun T : ℝ => z T⁻¹ / d) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_div,Function.comp_def] using (hz.comp tendsto_inv_nhdsGT_zero).div_const d
  apply (u.mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self)).congr'
  filter_upwards [self_mem_nhdsWithin] with T ht
  have aT : T ≠ 0 := ht.1.ne'
  rw [slope_def_field,at_zero,curve,add_sub_cancel_left,sub_zero,div_right_comm,
    mul_div_cancel_left₀ _ aT]

theorem positive_derivative (J d : ℝ) (ht : 0 < T) (h : HasDerivAt z (v T⁻¹) T⁻¹) :
    HasDerivAt (curve J d z) (speed d z v T) T := by
  have inv : HasDerivAt (fun x : ℝ => x⁻¹) (-1 / T^2) T := (hasDerivAt_id' T).inv ht.ne'
  have comp := h.comp T inv
  have hd := (((hasDerivAt_id' T).mul comp).div_const d).const_add J
  unfold speed
  rw [ite_eq_right ht.ne']
  change HasDerivAt (curve J d z) ((1 * z T⁻¹ + T * (v T⁻¹ * (-1/T^2))) / d) T at hd
  rw [show z T⁻¹ - T⁻¹ * v T⁻¹ = 1 * z T⁻¹ + T * (v T⁻¹ * (-1/T^2)) by
    field_simp
    ring]
  exact hd

theorem continuous_speed (d : ℝ) (pB : 0 < B)
    (hz : Tendsto z atTop (𝓝 0)) (hv : Tendsto (fun β => β * v β) atTop (𝓝 0))
    (diff : ∀ β ∈ Ioi B, HasDerivAt z (v β) β) (cont : ContinuousOn v (Ioi B)) :
    ContinuousOn (speed d z v) (Ico 0 B⁻¹) := by
  intro T hT
  rcases hT.1.eq_or_lt with rfl|ht
  · rw [← continuousWithinAt_sdiff_self,Ico_sdiff_left]
    have u : Tendsto (fun T : ℝ => (z T⁻¹ - T⁻¹ * v T⁻¹) / d) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_sub,neg_zero,zero_div,Function.comp_def] using
        ((hz.sub hv).div_const d).comp tendsto_inv_nhdsGT_zero
    unfold ContinuousWithinAt
    rw [show speed d z v 0 = 0 by simp [speed]]
    apply (u.mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self)).congr'
    filter_upwards [self_mem_nhdsWithin] with t h
    exact (ite_eq_right h.1.ne').symm
  · have b : B < T⁻¹ := (lt_inv_comm₀ ht pB).mp hT.2
    have c : ContinuousAt (fun x : ℝ => x⁻¹) T := continuousAt_inv₀ ht.ne'
    have p := ((diff _ b).continuousAt.comp c).sub
      (c.mul ((cont.continuousAt (Ioi_mem_nhds b)).comp c))
    apply ContinuousAt.continuousWithinAt
    apply (p.div_const d).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact ite_eq_right (ne_of_gt hx)

theorem regular (J d : ℝ) (pB : 0 < B)
    (hz : Tendsto z atTop (𝓝 0)) (hv : Tendsto (fun β => β * v β) atTop (𝓝 0))
    (diff : ∀ β ∈ Ioi B, HasDerivAt z (v β) β) (cont : ContinuousOn v (Ioi B)) :
    ContDiffOn ℝ 1 (curve J d z) (Ico 0 B⁻¹) := by
  have deriv (T : ℝ) (ht : T ∈ Ico 0 B⁻¹) :
      HasDerivWithinAt (curve J d z) (speed d z v T) (Ico 0 B⁻¹) T := by
    rcases ht.1.eq_or_lt with rfl|p
    · simpa [speed] using derivative_zero J d hz B⁻¹
    · exact (positive_derivative J d p (diff _ ((lt_inv_comm₀ p pB).mp ht.2))).hasDerivWithinAt
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ico _ _)]
  exact ⟨fun T ht => (deriv T ht).differentiableWithinAt,
    (continuous_speed d pB hz hv diff cont).congr fun T ht =>
      (deriv T ht).derivWithin (uniqueDiffOn_Ico _ _ T ht)⟩

end Thermal.Cooling
