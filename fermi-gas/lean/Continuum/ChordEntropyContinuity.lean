module

public import Continuum.ChordEntropyConstant

/-!
# The continuous-limit convention at von Neumann order

The derivative of the entropy profile is a logistic secant in the
Rényi order. Its mean-value bound is uniform near one and the secant
tends to the explicitly differentiated profile. The cubic bound on
the shift density then permits dominated convergence.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Real
open Continuum.LogisticLaw (density)
open Continuum.RenyiMean (profile)
open Continuum.ChordDensity (eta cubicConstant)
open Continuum.ShiftIntegral (coefficient)
open Continuum.SpectrumCount (domain)
namespace Continuum.ChordEntropy

theorem order_derivative (a u : ℝ) :
    HasDerivAt (fun α => sigmoid (α*u)) (density (a*u)*u) a := by
  have j := (Real.hasDerivAt_sigmoid (a*u)).comp a ((hasDerivAt_id' a).mul_const u)
  simpa only [Function.comp_def,mul_one,one_mul,density] using j

theorem order_slope_limit (u : ℝ) :
    Tendsto (fun a => slope a u) (𝓝 1) (𝓝 (slope 1 u)) := by
  have j := (order_derivative 1 u).tendsto_slope
  have h : Tendsto (fun a : ℝ => -a) (𝓝[≠] 1) (𝓝 (-1:ℝ)) :=
    (continuous_neg.continuousAt (x := (1:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have k := h.mul j
  rw [one_mul,neg_one_mul,show -(density u*u) = slope 1 u by
    rw [slope,ite_eq_left rfl]; ring] at k
  have c : Tendsto (fun a => slope a u) (𝓝[≠] 1) (𝓝 (slope 1 u)) := by
    apply k.congr'
    filter_upwards [self_mem_nhdsWithin] with a h
    have n : a ≠ 1 := mem_compl_singleton_iff.mp h
    rw [slope_def_field,slope,ite_eq_right n,one_mul]
    rw [show 1-a = -(a-1) by ring,div_neg]
    ring
  have t : ∀ᶠ a in 𝓝[{1}] (1:ℝ), a∈({1}:Set ℝ) := self_mem_nhdsWithin
  have e : Tendsto (fun a => slope a u) (𝓝[{1}] 1) (𝓝 (slope 1 u)) :=
    tendsto_nhds_of_eventually_eq (t.mono (fun a h => by rw [mem_singleton_iff.mp h]))
  have w := e.sup c
  rw [← nhdsWithin_union,union_compl_self,nhdsWithin_univ] at w
  exact w

theorem order_bound {a u : ℝ} (h : a ∈ Icc (1/2:ℝ) 2) :
    |slope a u| ≤ 2 * |u| * exp (-(1/2) * |u|) := by
  by_cases e : a = 1
  · subst a
    rw [slope,ite_eq_left rfl,abs_mul,abs_neg]
    have p : exp (-|u|) ≤ exp (-(1/2) * |u|) :=
      exp_le_exp.mpr (by nlinarith [abs_nonneg u])
    have v := mul_le_mul_of_nonneg_left ((density_bound u).trans p) (abs_nonneg u)
    exact v.trans (by nlinarith [abs_nonneg u,exp_nonneg (-(1/2) * |u|)])
  have z : ‖sigmoid (a*u)-sigmoid (1*u)‖ ≤
      (|u| * exp (-(1/2) * |u|))*‖a-1‖ := by
    apply Convex.norm_image_sub_le_of_norm_deriv_le
      (f := fun q => sigmoid (q*u)) (s := Icc (1/2:ℝ) 2)
      (fun q _ => (order_derivative q u).differentiableAt)
    · intro q j
      rw [(order_derivative q u).deriv,Real.norm_eq_abs,abs_mul]
      have v : exp (-(q * |u|)) ≤ exp (-(1/2) * |u|) := exp_le_exp.mpr (by
        nlinarith [mul_nonneg (sub_nonneg.mpr j.1) (abs_nonneg u)])
      have x := density_bound (q*u)
      rw [abs_mul,abs_of_nonneg (by linarith [j.1] : 0 ≤ q)] at x
      exact (mul_le_mul_of_nonneg_right (x.trans v) (abs_nonneg u)).trans_eq (by ring)
    · exact convex_Icc _ _
    · norm_num
    · exact h
  rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs] at z
  rw [slope,ite_eq_right e,abs_div,abs_mul,abs_of_nonneg (by linarith [h.1] : 0 ≤ a),
    abs_sub_comm 1 a]
  have t : 0 < |a-1| := abs_pos.mpr (sub_ne_zero.mpr e)
  apply (div_le_iff₀ t).mpr
  have j := mul_le_mul_of_nonneg_left z (by linarith [h.1] : 0 ≤ a)
  calc
    _ ≤ _ := j
    _ = a*(|u| * exp (-(1/2) * |u|) * |a-1|) := by ring
    _ ≤ 2 * |u| * exp (-(1/2) * |u|) * |a-1| := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h.2)
        (mul_nonneg (mul_nonneg (abs_nonneg u) (exp_nonneg (-(1/2) * |u|))) (abs_nonneg (a-1)))]

theorem slope_measurable (a : ℝ) : Measurable (slope a) := by
  by_cases h : a = 1
  · subst a
    rw [show slope 1 = (fun u => -u*density u) from funext (fun u => by simp [slope])]
    unfold density
    fun_prop
  exact (continuous_iff_continuousAt.mpr (fun u => (slope_derivative h u).continuousAt)).measurable

theorem slope_eta_limit :
    Tendsto (fun a => ∫ u, slope a u*eta u) (𝓝 (1:ℝ))
      (𝓝 (∫ u, slope 1 u*eta u)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (bound := fun u => 2*cubicConstant*tailWeight (1/2) 4 u)
    (Eventually.of_forall fun a => ((slope_measurable a).mul ChordDensity.eta_measurable).aestronglyMeasurable)
    ?_ ((weight_integrable (by norm_num : 0 < (1/2:ℝ)) 4).const_mul _) ?_
  · filter_upwards [Ioo_mem_nhds (show (1/2:ℝ) < 1 by norm_num)
      (show (1:ℝ) < 2 by norm_num)] with a ha
    apply ae_of_all _ fun u => ?_
    rw [Real.norm_eq_abs,abs_mul]
    have w := mul_le_mul (order_bound (u := u) (Ioo_subset_Icc_self ha)) (ChordDensity.eta_bound u)
      (abs_nonneg _) (by positivity : 0 ≤ 2 * |u| * exp (-(1/2) * |u|))
    unfold tailWeight
    refine w.trans_eq ?_
    ring
  · exact ae_of_all _ fun u => (order_slope_limit u).mul tendsto_const_nhds

theorem entropy_coordinate (α : ℝ) :
    coefficient domain ChordDensity.density (Renyi.entropy α) =
      Complex.ofReal (∫ u, slope α u*eta u) := by
  rw [ChordDensity.transfer]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun u => by
    change deriv (Renyi.entropy α) (sigmoid u)*density u*eta u = slope α u*eta u
    rw [coordinate_derivative (h := profile α) (g := slope α) (fun _ => rfl)
      (fun _ k => TestDerivative.entropy k α) profile_derivative u]

theorem paper_eq_slope {α : ℝ} (p : 0 < α) :
    paperConstant α =
      (∫ u, slope α u*eta u) -
      RenyiMean.value α*(coefficient domain ChordDensity.density VarianceResolvent.variance).re +
      b α*(1+Real.eulerMascheroniConstant) := by
  have j := congrArg Complex.re (difference p)
  rw [entropy_coordinate,Complex.sub_re,Complex.ofReal_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re] at j
  linarith

theorem paper_continuous_at_one : ContinuousAt paperConstant 1 := by
  have cb : ContinuousAt b (1:ℝ) := by unfold b; fun_prop (disch := norm_num)
  have cv : ContinuousAt RenyiMean.value (1:ℝ) := by
    rw [show RenyiMean.value = fun a => π^2*b a from funext weight_eq]
    exact cb.const_mul _
  let v := (coefficient domain ChordDensity.density VarianceResolvent.variance).re
  let c := 1+Real.eulerMascheroniConstant
  have j : Tendsto (fun _ : ℝ => v) (𝓝 1) (𝓝 v) := tendsto_const_nhds
  have k : Tendsto (fun _ : ℝ => c) (𝓝 1) (𝓝 c) := tendsto_const_nhds
  have t := (slope_eta_limit.sub (cv.tendsto.mul j)).add (cb.tendsto.mul k)
  dsimp only [v,c] at t
  rw [← paper_eq_slope zero_lt_one] at t
  apply t.congr'
  filter_upwards [Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num)] with a ha
  exact (paper_eq_slope ha).symm

/-- The literal off-one integral in the paper converges to the value
obtained by the separate von Neumann Fourier evaluation. -/
theorem paper_one_limit :
    Tendsto (fun α : ℝ => ∫ x in Ioi 0, (1/(1-α)) *
      (α/(sinh x)^2 - 1/(sinh x*sinh (x/α)) -
        (1-α^2)/(6*α)*exp (-2*x))/x) (𝓝[≠] 1) (𝓝 (paperConstant 1)) := by
  apply paper_continuous_at_one.tendsto.mono_left nhdsWithin_le_nhds |>.congr'
  have v : ∀ᶠ a : ℝ in 𝓝[≠] 1, 0 < a := nhdsWithin_le_nhds
    (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [self_mem_nhdsWithin,v] with a ha hv
  exact (paper_constant_other hv (mem_compl_singleton_iff.mp ha)).2

#print axioms paper_continuous_at_one
#print axioms paper_one_limit

end Continuum.ChordEntropy
