module

public import Continuum.ThermalKernel

/-!
# The Fourier formula for absolute value

Regularize the singular density by a rescaled Cauchy density.
The same integrable bound works at every regularization scale.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace Continuum.AbsoluteCosine

def test (a h t : ℝ) := (1-cos (t*a)) / (π*(h^2+t^2))

theorem nonneg (a h t : ℝ) : 0 ≤ test a h t :=
  div_nonneg (sub_nonneg.mpr (cos_le_one _)) (by positivity)

theorem bound (a h t : ℝ) :
    ‖test a h t‖ ≤ ((a^2+2)/π)*(1+t^2)⁻¹ := by
  rw [Real.norm_eq_abs,abs_of_nonneg (nonneg a h t),test]
  by_cases q : t = 0
  · rw [q,zero_mul,cos_zero,sub_self,zero_div]
    positivity
  rw [← div_eq_mul_inv,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have w : 1-cos (t*a) ≤ a^2*t^2 := by
    nlinarith only [one_sub_sq_div_two_le_cos (x := t*a),sq_nonneg (t*a)]
  have z : (1-cos (t*a))*(1+t^2) ≤ (a^2+2)*(h^2+t^2) := by
    have k : 1-cos (t*a) ≤ 2 := by linarith only [neg_one_le_cos (t*a)]
    linarith only [w,mul_le_mul_of_nonneg_right k (sq_nonneg t),
      mul_nonneg (show 0 ≤ a^2+2 by positivity) (sq_nonneg h)]
  nlinarith only [mul_le_mul_of_nonneg_left z pi_pos.le]

theorem integrable (a h : ℝ) : Integrable (test a h) :=
  (integrable_inv_one_add_sq.const_mul ((a^2+2)/π)).mono'
    (by apply Measurable.aestronglyMeasurable; unfold test; fun_prop) (ae_of_all _ (bound a h))

theorem regularized (a : ℝ) {h : ℝ} (p : 0 < h) :
    (∫ t, test a h t) = (1-exp (-(h*|a|)))/h := by
  have i : Integrable (fun t => cos (t*(h*a))) CauchyRay.law :=
    Cosine.bounded (by fun_prop) (fun _ => abs_cos_le_one _)
  have e : (∫ t, 1-cos (t*(h*a)) ∂CauchyRay.law) = 1-exp (-(h*|a|)) := by
    rw [integral_sub (integrable_const _) i,integral_const,probReal_univ,one_smul,
      CauchyRay.cosine,abs_mul,abs_of_pos p]
  rw [← e,CauchyRay.formula,eq_div_iff p.ne',mul_comm _ h]
  have w := Measure.integral_comp_mul_left (test a h) h
  rw [abs_of_pos (inv_pos.mpr p),smul_eq_mul] at w
  rw [show (∫ t, test a h t) = h*∫ t, test a h (h*t) by rw [w,mul_inv_cancel_left₀ p.ne'],
    ← mul_assoc,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  beta_reduce
  rw [test,CauchyRay.pdf,smul_eq_mul,mul_pow,← mul_one_add,show t*(h*a) = h*t*a by ring]
  field_simp

theorem formula (a : ℝ) : (∫ t, test a 0 t) = |a| := by
  have v : Tendsto (fun h => ∫ t, test a h t) (𝓝[>] 0) (𝓝 (∫ t, test a 0 t)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ => ((a^2+2)/π)*(1+t^2)⁻¹)
      (Eventually.of_forall fun h => (integrable a h).aestronglyMeasurable)
      (Eventually.of_forall fun h => ae_of_all _ (bound a h))
      (integrable_inv_one_add_sq.const_mul _) ?_
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff]] with t p
    apply ContinuousAt.continuousWithinAt
    unfold test
    fun_prop (disch := positivity)
  refine tendsto_nhds_unique v ?_
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have w : Tendsto (fun h : ℝ => h*a^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).mul_const (a^2)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ w
  filter_upwards [self_mem_nhdsWithin] with h p
  change 0 < h at p
  rw [regularized a p,Real.norm_eq_abs,div_sub' p.ne',abs_div,abs_of_pos p,div_le_iff₀ p]
  refine (ExponentialChord.bounds (mul_nonneg p.le (abs_nonneg a))).2.2.2.trans_eq ?_
  rw [mul_pow,sq_abs]; ring

end Continuum.AbsoluteCosine
