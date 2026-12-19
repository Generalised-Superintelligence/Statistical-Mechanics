module

public import Continuum.ChordPhase
public import Continuum.CosineAverage
public import Continuum.LogChord

/-!
# Square-root control of the averaged endpoint contribution
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology Real
open scoped Classical
open Continuum.ChordPhase
namespace Continuum.ChordProfile

variable {a b r : ℝ}

private theorem control {f : ℝ → ℝ} (m : Measurable f) (p : 0 < r)
    (i : ∀ t : ℝ, 0 < t → |f t| ≤ a)
    (j : ∀ t : ℝ, 0 < t → |f t| ≤ b * (t^2)⁻¹) :
    IntegrableOn f (Ioi 0) ∧ |∫ t in Ioi 0, f t| ≤ a*r + b*r⁻¹ := by
  have h : IntegrableOn (fun t : ℝ => (t^2)⁻¹) (Ioi r) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) p).congr_fun
      (fun x hx => ?_) measurableSet_Ioi
    change x ^ (-2 : ℝ) = (x ^ 2)⁻¹
    rw [rpow_neg (p.trans hx).le,rpow_two]
  have k : ∫ t in Ioi r, (t^2)⁻¹ = r⁻¹ := by
    have e : (∫ t : ℝ in Ioi r, t ^ (-2 : ℝ)) = r⁻¹ := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) p]
      norm_num [rpow_neg_one]
    rw [← e]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change (x ^ 2)⁻¹ = x ^ (-2 : ℝ)
    rw [rpow_neg (p.trans hx).le,rpow_two]
  have l : IntegrableOn (fun _ => a) (Ioc 0 r) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have x : ∀ᵐ t ∂volume.restrict (Ioc 0 r), ‖f t‖ ≤ a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t u
    exact (Real.norm_eq_abs _).trans_le (i t u.1)
  have y : ∀ᵐ t ∂volume.restrict (Ioi r), ‖f t‖ ≤ b * (t^2)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t u
    exact (Real.norm_eq_abs _).trans_le (j t (p.trans u))
  have u : IntegrableOn f (Ioc 0 r) := l.mono' m.aestronglyMeasurable x
  have w : IntegrableOn f (Ioi r) := (h.const_mul b).mono' m.aestronglyMeasurable y
  rw [← Ioc_union_Ioi_eq_Ioi p.le,setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi u w,← Real.norm_eq_abs]
  refine ⟨u.union w,(norm_add_le _ _).trans (add_le_add ?_ ?_)⟩
  · refine (norm_integral_le_of_norm_le l x).trans_eq ?_
    rw [setIntegral_const,volume_real_Ioc,sub_zero,max_eq_left p.le,smul_eq_mul,mul_comm]
  · refine (norm_integral_le_of_norm_le (h.const_mul b) y).trans_eq ?_
    rw [integral_const_mul,k]

theorem finite (v d : ℝ) : IntegrableOn (sectionValue v d) (Ioi 0) :=
  (control ((measurable v).comp (measurable_const.prodMk measurable_id)) zero_lt_one
    (fun t _ => uniform v d t) (fun _ p => decay v d p)).1

theorem holder (v : ℝ) (h : 0 < d) :
    |profile v d - profile v 0| ≤ 40 * cost v * √d := by
  have m (s : ℝ) : Measurable (sectionValue v s) :=
    (measurable v).comp (measurable_const.prodMk measurable_id)
  have r := sqrt_pos_of_pos h
  have l := control ((m d).sub (m 0)) (inv_pos.mpr r)
    (fun _ p => near v h p) (b := 16*cost v)
    (fun t p => (abs_sub _ _).trans ((add_le_add (decay v d p) (decay v 0 p)).trans_eq
      (by ring)))
  rw [profile,profile,← mul_sub,← integral_sub (finite v d) (finite v 0),abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left l.2 zero_le_two).trans_eq ?_
  rw [inv_inv,show 4*cost v*d*(√d)⁻¹ = 4*cost v*√d by
    field_simp
    rw [sq_sqrt h.le]]
  ring

/-- The real-shift correction after subtraction of the field-one response. -/
def correction (v : ℝ) :=
  (1/π) * ∫ x in Ioi (0:ℝ), (sin (v * (x/π)) - v * sin (x/π)) / sinh x ^ 2

/-- The frequency integral with the kernel obtained by averaging the
oscillatory cutoff over a factor of two in the radius. -/
def averaged (v R : ℝ) :=
  (2/π^2) * ∫ t in Ioi 0, CosineAverage.kernel t * profile v (t/R)

theorem value (v : ℝ) : correction v = (1/π) * profile v 0 := by
  rw [profile]
  simp only [sectionValue,ite_true,chord]
  rw [LogChord.substitution (phase v)]
  unfold correction phase
  simp only [show ∀ x : ℝ, 2*x / (2*π) = x / π by intro x; ring]

theorem estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v R : ℝ), 0 < R →
      |averaged v R - correction v| ≤ C * (1 + |v| + v^2) / √R := by
  obtain ⟨A,h,g⟩ := CosineAverage.uniform_average_error
  refine ⟨(2/π^2)*A*40,by positivity,?_⟩
  intro v R p
  have a := positive v
  have f := g (profile v) (40 * cost v) R (profile_measurable v) (by positivity) p
    (fun _ q => holder v q)
  rw [averaged,value,show 1/π * profile v 0 = 2/π^2 * (π/2 * profile v 0) by
    field_simp,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2/π^2)]
  refine (mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ 2/π^2)).trans_eq ?_
  unfold cost
  ring

theorem integrable_correction (v : ℝ) :
    IntegrableOn (fun x => (sin (v * (x/π)) - v * sin (x/π)) / sinh x ^ 2) (Ioi 0) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    LogChord.jacobian LogChord.injective (fun t => phase v (log (1+1/t)))
  rw [LogChord.image] at h
  have b : IntegrableOn (fun t => phase v (log (1+1/t))) (Ioi 0) := by
    exact (finite v 0).congr_fun (fun _ _ => by simp [sectionValue,chord]) measurableSet_Ioi
  refine IntegrableOn.congr_fun ((h.mp b).const_mul (2:ℝ)) (fun x p => ?_) measurableSet_Ioi
  simp only [smul_eq_mul,LogChord.inverse,LogChord.jacobian_abs x p,phase,
    show 2*x / (2*π) = x / π by ring]
  ring

theorem uniform_bound (v d : ℝ) : |profile v d| ≤ 18 * cost v := by
  have m : Measurable (sectionValue v d) :=
    (measurable v).comp (measurable_const.prodMk measurable_id)
  have k := (control m zero_lt_one (fun t _ => uniform v d t) (fun _ p => decay v d p)).2
  rw [profile,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [inv_one] at k
  linarith

theorem cutoff (v : ℝ) (p : 2 < d) : profile v d = 0 := by
  have h : 0 < d := by linarith
  have r : 1/d < 1/2 := (div_lt_div_iff₀ h (by norm_num : (0:ℝ) < 2)).mpr (by linarith)
  rw [profile,setIntegral_eq_zero_of_forall_eq_zero (fun t (u : 0 < t) => by
    simp only [sectionValue,ite_eq_right h.ne',ite_eq_right (show ¬ t ≤ 1/d - 1/2 by linarith)]),mul_zero]

theorem profile_integrable (v : ℝ) : IntegrableOn (profile v) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 2)]
  refine IntegrableOn.union ?_ (integrableOn_zero.congr_fun
    (fun _ p => (cutoff v p).symm) measurableSet_Ioi)
  refine (integrableOn_const (C := 18*cost v) measure_Ioc_lt_top.ne).mono'
    (profile_measurable v).aestronglyMeasurable (ae_of_all _ fun d => ?_)
  rw [Real.norm_eq_abs]
  exact uniform_bound v d

end Continuum.ChordProfile
