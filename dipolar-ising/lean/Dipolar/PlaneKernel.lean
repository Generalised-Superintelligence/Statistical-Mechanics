module

public import Dipolar.ThetaGap
public import Dipolar.StaggerBound

/-!
# The inverse cube on the square lattice

The origin has weight zero. The two-dimensional series is absolutely
summable, including on both coordinate axes. In the mixed difference
of its cosine symbol the origin vanishes before taking the integral.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter Topology
open Dipolar.Wave Dipolar.KernelBounds Dipolar.GaussianProduct Dipolar.GaussianTheta

namespace Dipolar.PlaneKernel

abbrev Site := ℤ × ℤ

def radiusSq (a : Site) : ℝ := (a.1:ℝ)^2 + (a.2:ℝ)^2
def interaction (a : Site) : ℝ := radiusSq a ^ (-(3/2:ℝ))

theorem origin : interaction (0,0) = 0 := by
  simp [interaction,radiusSq,Real.zero_rpow (by norm_num : -(3/2:ℝ) ≠ 0)]

theorem nonnegative (a : Site) : 0 ≤ interaction a := by
  unfold interaction radiusSq
  positivity

theorem swap (i j : ℤ) : interaction (j,i) = interaction (i,j) := by
  simp [interaction,radiusSq,add_comm]

theorem even_left (i j : ℤ) : interaction (-i,j) = interaction (i,j) := by
  simp [interaction,radiusSq]

theorem even_right (i j : ℤ) : interaction (i,-j) = interaction (i,j) := by
  simp [interaction,radiusSq]

theorem radius_pos {a : Site} (h : a ≠ (0,0)) : 0 < radiusSq a := by
  by_cases u : a.1 = 0
  · have v : a.2 ≠ 0 := fun e => h (Prod.ext u e)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (by exact_mod_cast v))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (by exact_mod_cast u)) (sq_nonneg _)

theorem summable : Summable interaction := by
  have nn : 0 ≤ transverse := by
    intro i
    change 0 ≤ transverse i
    unfold transverse
    split <;> positivity
  have b (i j : ℤ) (p : i ≠ 0) : interaction (i,j) ≤ transverse i * transverse j := by
    have h : (1:ℝ) ≤ |(i:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |i| by have t := abs_pos.mpr p;omega)
    have w := term_bound false h j
    rw [Periodization.mode,ite_eq_right (by decide : false ≠ true),one_mul,Real.norm_eq_abs,
      coefficient,sq_abs] at w
    rw [show transverse i = |(i:ℝ)|^(-(3/2:ℝ)) by simp [transverse,p],mul_comm]
    exact (le_abs_self _).trans w
  refine (transverse_sum.mul_of_nonneg transverse_sum nn nn).of_nonneg_of_le nonnegative ?_
  rintro ⟨i,j⟩
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j
      exact origin.le.trans (mul_nonneg (nn _) (nn _))
    · rw [swap,mul_comm]; exact b _ _ hj
  · exact b i j hi

def delta (k : ℤ) (x : ℝ) := cos (k*x) - cos (k*π)
def mixed (a : Site) (x y : ℝ) := delta a.1 x * delta a.2 y

theorem delta_bound (k : ℤ) (x : ℝ) : ‖delta k x‖ ≤ 2 := by
  rw [Real.norm_eq_abs,delta]
  exact (abs_sub _ _).trans (by linarith [abs_cos_le_one (k*x),abs_cos_le_one (k*π)])

theorem mixed_bound (a : Site) (x y : ℝ) : ‖mixed a x y‖ ≤ 4 := by
  rw [mixed,norm_mul,show (4:ℝ) = 2*2 by norm_num]
  exact mul_le_mul (delta_bound _ _) (delta_bound _ _) (norm_nonneg _) (by norm_num)

def gamma := Real.Gamma (3/2)
def density (t : ℝ) := t ^ ((3:ℝ)/2 - 1) / gamma
def integrand (x y : ℝ) (a : Site) (t : ℝ) :=
  density t * exp (-(radiusSq a * t)) * mixed a x y

theorem gamma_bounds : 0 < gamma ∧ gamma ≤ 1 := by
  refine ⟨Gamma_pos_of_pos (by norm_num),?_⟩
  rw [gamma,show (3:ℝ)/2=1/2+1 by norm_num,Gamma_add_one (by norm_num),Gamma_one_half_eq]
  linarith only [show √π ≤ 2 from sqrt_le_iff.mpr ⟨by norm_num,by linarith [pi_lt_four]⟩]

theorem density_nn {t : ℝ} (ht : 0 < t) : 0 ≤ density t :=
  div_nonneg (by positivity) gamma_bounds.1.le

theorem density_lower {t : ℝ} (ht : 1 ≤ t) : 1 ≤ density t := by
  rw [density,le_div_iff₀ gamma_bounds.1,one_mul]
  exact gamma_bounds.2.trans (one_le_rpow ht (by norm_num))

theorem radial_int {a : Site} (h : a ≠ (0,0)) :
    IntegrableOn (fun t => density t * exp (-(radiusSq a * t))) (Ioi 0) := by
  have s := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (3:ℝ)/2 - 1)
    (by norm_num) (by norm_num) (radius_pos h)
  simpa only [IntegrableOn,density,div_mul_eq_mul_div,rpow_one,neg_mul] using s.div_const gamma

theorem radial_eq {a : Site} (h : a ≠ (0,0)) :
    (∫ t in Ioi 0, density t * exp (-(radiusSq a * t))) = interaction a := by
  simp only [density,div_mul_eq_mul_div]
  rw [integral_div,integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (radius_pos h),
    gamma,mul_div_cancel_right₀ _ (Gamma_pos_of_pos (by norm_num : (0:ℝ)<3/2)).ne',interaction,one_div,
    Real.inv_rpow (radius_pos h).le,Real.rpow_neg (radius_pos h).le]

theorem integrable (x y : ℝ) (a : Site) : IntegrableOn (integrand x y a) (Ioi 0) := by
  by_cases h : a = (0,0)
  · unfold integrand; simp [h,mixed,delta,IntegrableOn]
  exact (radial_int h).mul_const _

theorem integral_eq (x y : ℝ) (a : Site) :
    (∫ t in Ioi 0, integrand x y a t) = interaction a * mixed a x y := by
  by_cases h : a = (0,0)
  · simp [h,integrand,mixed,delta]
  rw [← radial_eq h,← integral_mul_const]; rfl

theorem norm_sum (x y : ℝ) :
    Summable (fun a => ∫ t in Ioi 0, ‖integrand x y a t‖) := by
  refine (summable.mul_right 4).of_nonneg_of_le (fun _ => integral_nonneg fun _ =>
    norm_nonneg _) fun a => ?_
  by_cases h : a = (0,0)
  · simp [h,integrand,mixed,delta,origin]
  have e : (∫ t in Ioi 0, ‖integrand x y a t‖) =
      (∫ t in Ioi 0, density t * exp (-(radiusSq a * t))) * ‖mixed a x y‖ := by
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [integrand,norm_mul,Real.norm_of_nonneg (mul_nonneg (density_nn ht) (exp_pos _).le)]
  rw [e,radial_eq h]
  exact mul_le_mul_of_nonneg_left (mixed_bound _ _ _) (nonnegative a)

theorem sum_integrable {α ι : Type*} [MeasurableSpace α] [Countable ι] {μ : Measure α}
    {F : ι → α → ℝ} (h : ∀ i, Integrable (F i) μ)
    (s : Summable (fun i => ∫ t, ‖F i t‖ ∂μ)) :
    Integrable (fun t => ∑' i, F i t) μ := by
  have meas := fun i => (h i).aestronglyMeasurable
  have fin : (∑' i, ∫⁻ t, ‖F i t‖ₑ ∂μ) ≠ ⊤ := by
    have e (i : ι) : (∫⁻ t, ‖F i t‖ₑ ∂μ) = ENNReal.ofReal (∫ t, ‖F i t‖ ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal (h i).norm
        (Eventually.of_forall fun _ => norm_nonneg _)]
      simp [Real.eNorm_eq_ofReal_abs]
    simp_rw [e]
    exact s.tsum_ofReal_ne_top
  refine ⟨?_,?_⟩
  · exact AEStronglyMeasurable.tsum meas
  · rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt (lintegral_mono fun t => eNorm_tsum_le_tsum_eNorm (f := fun i => F i t)) ?_
    rw [lintegral_tsum (fun i => (meas i).aemeasurable.eNorm)]
    exact lt_top_iff_ne_top.mpr fin

end Dipolar.PlaneKernel
