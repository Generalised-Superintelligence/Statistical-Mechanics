module

public import Continuum.LocalProfile
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Why a nonzero logarithmic term is necessary

If the normalized pairing stayed bounded, a linear lower bound on
one deficit would force a finite first moment on the other side.
Its deficit would then have zero directional derivative at the origin.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real ProbabilityTheory
open scoped RealInnerProductSpace
open Continuum.Cosine Continuum.CosineLaw Continuum.DampedPair
namespace Continuum.FirstMoment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {K r : ℝ}

def lower (ν : Measure E) (K r : ℝ) :=
  0 < K ∧ 0 < r ∧ ∀ x, ‖x‖ ≤ r → ‖x‖ ≤ K*deficit ν x

theorem scalar (s : ℝ) :
    Tendsto (fun R : ℝ => R*(1-cos (R⁻¹*s))) atTop (𝓝 0) := by
  by_cases u : s = 0
  · simp [u]
  have v : Tendsto (fun R : ℝ => R⁻¹*s) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (tendsto_inv_atTop_nhdsGT_zero.mono_right nhdsWithin_le_nhds).mul_const s
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R p
    exact mul_ne_zero (inv_ne_zero p.ne') u
  have t := (Real.tendsto_one_sub_cos_div_nhdsNE_zero.comp v).mul_const s
  rw [zero_mul] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R p
  simp only [Function.comp_apply]
  field_simp

omit [FiniteDimensional ℝ E] [IsFiniteMeasure μ] in
theorem flat (i : Integrable (fun x => ‖x‖) μ) (v : E) :
    Tendsto (fun R : ℝ => R*deficit μ (R⁻¹ • v)) atTop (𝓝 0) := by
  let f (R : ℝ) (x : E) := R*cost x (R⁻¹ • v)
  have h : Tendsto (fun R => ∫ x, f R x ∂μ) atTop (𝓝 (∫ _x : E, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖x‖*‖v‖)
      (Eventually.of_forall fun R => (show Continuous (f R) by unfold f cost; fun_prop).aestronglyMeasurable)
      ?_ (i.mul_const _) (ae_of_all _ fun x => ?_)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with R p
      refine ae_of_all _ fun x => ?_
      have a := abs_cos_sub_cos_le 0 (R⁻¹*⟪x,v⟫)
      rw [cos_zero,zero_sub,abs_neg,abs_mul,abs_of_pos (inv_pos.mpr p)] at a
      unfold f
      rw [cost,real_inner_smul_right,Real.norm_eq_abs,abs_mul,abs_of_pos p]
      refine (mul_le_mul_of_nonneg_left a p.le).trans ?_
      rw [mul_inv_cancel_left₀ p.ne']
      exact abs_real_inner_le_norm _ _
    · simp only [f,cost,real_inner_smul_right]
      exact scalar _
  simpa only [f,integral_const_mul,integral_zero,deficit] using h

omit [FiniteDimensional ℝ E] in
theorem finite {B : ℝ} (l : lower ν K r)
    (b : ∀ᶠ R in atTop, value μ ν R ≤ B) : Integrable (fun x => ‖x‖) μ := by
  obtain ⟨k,p,h⟩ := l
  have piece (R : ℝ) : IntegrableOn (fun x : E => ‖x‖) (Metric.closedBall 0 (R*r)) μ := by
    apply IntegrableOn.of_bound (measure_lt_top _ _) continuous_norm.aestronglyMeasurable (R*r)
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    simpa [Metric.mem_closedBall] using hx
  apply (aecover_closedBall (x := (0:E)) (tendsto_id.atTop_mul_const p)).integrable_of_integral_bounded_of_nonneg_ae
    (K*B) piece _ _
  · exact ae_of_all _ fun _ => norm_nonneg _
  filter_upwards [b,eventually_gt_atTop (0:ℝ)] with R br pos
  let g (x : E) := K*(R*deficit ν (R⁻¹ • x))
  have j : Integrable g μ := ((Continuum.Cosine.integral μ ν _).const_mul R).const_mul K
  have y := piece R
  refine (integral_mono_ae y j.integrableOn ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    have a : ‖R⁻¹ • x‖ ≤ r := by
      rw [norm_smul_of_nonneg (inv_pos.mpr pos).le,inv_mul_le_iff₀ pos]
      simpa [Metric.mem_closedBall] using hx
    have z := mul_le_mul_of_nonneg_left (h _ a) pos.le
    rw [norm_smul_of_nonneg (inv_pos.mpr pos).le,mul_inv_cancel_left₀ pos.ne',mul_left_comm] at z
    exact z
  refine (setIntegral_le_integral j (ae_of_all _ fun x => mul_nonneg k.le (mul_nonneg pos.le
    (LocalProfile.positive ν _)))).trans ?_
  simp only [g,integral_const_mul]
  exact mul_le_mul_of_nonneg_left br k.le

omit [FiniteDimensional ℝ E] in
theorem strict [Nontrivial E] {A B C K' r' : ℝ}
    (l : lower ν K r) (m : lower μ K' r') (p : 0 ≤ C)
    (expansion : ∀ R : ℝ, 1 ≤ R → |value μ ν R - (A*log R+B)| ≤ C / R^(1/3:ℝ)) :
    0 < A := by
  by_contra! a
  have b : ∀ᶠ R in atTop, value μ ν R ≤ C+B := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with R q
    have k := (le_abs_self _).trans ((expansion R q).trans (div_le_self p
      (Real.one_le_rpow q (by norm_num : (0:ℝ) ≤ 1/3))))
    linarith only [k,mul_nonpos_of_nonpos_of_nonneg a (Real.log_nonneg q)]
  obtain ⟨v,j⟩ := exists_ne (0:E)
  obtain ⟨u,t,h⟩ := m
  have z := ((flat (finite l b) v).const_mul K')
  rw [mul_zero] at z
  have w : ‖v‖ ≤ 0 := by
    apply ge_of_tendsto z
    filter_upwards [eventually_gt_atTop (0:ℝ),
      (tendsto_id.atTop_mul_const t).eventually_ge_atTop ‖v‖] with R pos hi
    have e : ‖R⁻¹ • v‖ ≤ r' := by
      rw [norm_smul_of_nonneg (inv_pos.mpr pos).le,inv_mul_le_iff₀ pos]
      exact hi
    have d := mul_le_mul_of_nonneg_left (h _ e) pos.le
    rw [norm_smul_of_nonneg (inv_pos.mpr pos).le,mul_inv_cancel_left₀ pos.ne',mul_left_comm] at d
    exact d
  exact (norm_pos_iff.mpr j).not_ge w

end Continuum.FirstMoment
