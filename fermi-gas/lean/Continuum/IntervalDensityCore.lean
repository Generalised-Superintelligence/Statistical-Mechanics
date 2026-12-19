module

public import Continuum.TraceTests

/-!
# Endpoint estimates for the centered count of a positive spectrum
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Classical
open Continuum.LevelCount (mark count)
open Continuum.SpectrumCount (domain)
open Continuum.EndpointShift (Tails)
open Continuum.ShiftIntegral (coefficient)
namespace Continuum.IntervalDensity

def centered {ι : Type*} (e : ι → ℝ) (t : ℝ) : ℂ :=
  SpectrumCount.density e t - (↑(∑' i, e i) : ℂ)

variable {ι : Type*} {e : ι → ℝ}

theorem centered_integrable (p : Summable e) (v : ∀ i, 0 ≤ e i) :
    Integrable (centered e) domain := by
  have k : IsFiniteMeasure domain := ⟨by
    simp [domain]⟩
  exact (SpectrumCount.density_finite p v).sub (integrable_const _)

private theorem single_integrable (a : ℝ) (_v : a ∈ Icc (0:ℝ) 1) :
    Integrable (mark a) domain :=
  ((integrableOn_const (s := Ioo 0 a) (by simp)).integrable_indicator
    measurableSet_Ioo).integrableOn

private theorem mark_integral (a : ℝ) (v : a ∈ Icc (0:ℝ) 1) :
    (∫ t, mark a t ∂domain) = a := by
  rw [domain,mark,integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo le_rfl v.2),
    setIntegral_const,Real.volume_real_Ioo,sub_zero,max_eq_left v.1,smul_eq_mul,mul_one]

private theorem mark_bounds (a t : ℝ) : 0 ≤ mark a t ∧ mark a t ≤ 1 := by
  by_cases h : t ∈ Ioo 0 a <;> simp [mark,h]

private theorem single_bound {a l w : ℝ} (v : a ∈ Icc (0:ℝ) 1) (h : 0 < w) :
    (∫ t in Icc l (l+w), |mark a t - a| ∂domain) ≤
      2 * min w (min a (1-a)) := by
  let J := Icc l (l+w)
  have k : IsFiniteMeasure domain := ⟨by
    simp [domain]⟩
  have i := single_integrable a v
  have j : Integrable (fun t => |mark a t - a|) domain := (i.sub (integrable_const a)).abs
  have A : (∫ t, |mark a t-a| ∂domain) ≤ 2*a := by
    calc
      _ ≤ ∫ t, (mark a t + a) ∂domain :=
        integral_mono j (i.add (integrable_const a)) fun t => by
          have x := abs_sub (mark a t) a
          rwa [abs_of_nonneg (mark_bounds a t).1,abs_of_nonneg v.1] at x
      _ = _ := by
        rw [integral_add i (integrable_const a),mark_integral a v,integral_const]
        simp [domain,Real.volume_real_Ioo]
        ring
  have B : (∫ t, |mark a t-a| ∂domain) ≤ 2*(1-a) := by
    have u : Integrable (fun t => 1-mark a t) domain := (integrable_const (1:ℝ)).sub i
    calc
      _ ≤ ∫ t, (1-mark a t + (1-a)) ∂domain :=
        integral_mono j (u.add (integrable_const (1-a))) fun t => by
          have z := abs_sub (1-mark a t) (1-a)
          rw [abs_of_nonneg (sub_nonneg.mpr (mark_bounds a t).2),
            abs_of_nonneg (sub_nonneg.mpr v.2)] at z
          rwa [show (1-mark a t)-(1-a) = -(mark a t-a) by ring, abs_neg] at z
      _ = _ := by
        rw [integral_add u (integrable_const (1-a)),integral_sub (integrable_const (1:ℝ)) i,
          mark_integral a v]
        simp [integral_const,domain,Real.volume_real_Ioo]
        ring
  have P := setIntegral_le_integral (s:=J) j (ae_of_all _ fun t => abs_nonneg _)
  have C : (∫ t in J, |mark a t-a| ∂domain) ≤ w := by
    have u : (∫ t in J, |mark a t-a| ∂domain) ≤ ∫ _ in J, (1:ℝ) ∂domain :=
      integral_mono j.integrableOn (integrable_const _).integrableOn fun t => by
        rw [abs_le]
        obtain ⟨m,n⟩ := mark_bounds a t
        constructor <;> linarith [v.1,v.2]
    rw [setIntegral_const,smul_eq_mul,mul_one] at u
    refine u.trans ?_
    rw [domain,Measure.real,Measure.restrict_apply (show MeasurableSet J from measurableSet_Icc)]
    change volume.real (J ∩ Ioo (0:ℝ) 1) ≤ _
    refine (measureReal_mono inter_subset_left measure_Icc_lt_top.ne).trans_eq ?_
    simp [Real.volume_real_Icc,max_eq_left h.le]
  rcases min_choice w (min a (1-a)) with W|W
  · rw [W]
    exact C.trans (by linarith)
  rw [W]
  rcases min_choice a (1-a) with E|E
  · rw [E]; exact P.trans A
  rw [E]
  exact P.trans B

theorem centered_local {q l w : ℝ} (p : Summable e) (v : ∀ i, e i ∈ Icc (0:ℝ) 1)
    (a : 0 < q) (b : q ≤ 1) (h : Summable (fun i => min (e i) (1-e i) ^ q))
    (k : 0 < w) :
    (∫ t in Icc l (l+w), ‖centered e t‖ ∂domain) ≤
      (2*(∑' i, min (e i) (1-e i)^q))*w^(1-q) := by
  let J := Icc l (l+w)
  have fin : IsFiniteMeasure domain := ⟨by simp [domain]⟩
  let _ := p.countable_support.to_subtype
  let F := fun (i : Function.support e) t => |mark (e i) t-e i|
  have m (i : Function.support e) : Integrable (F i) (domain.restrict J) :=
    (((single_integrable (e i) (v i)).sub (integrable_const (e i))).abs).integrableOn
  have u (i : Function.support e) :
      (∫ t, ‖F i t‖ ∂domain.restrict J) ≤ 2*(min (e i) (1-e i)^q*w^(1-q)) := by
    simp_rw [F,Real.norm_eq_abs,abs_abs]
    refine (single_bound (v i) k).trans ?_
    exact mul_le_mul_of_nonneg_left ((LocalShift.capped (le_min (v i).1 (sub_nonneg.mpr (v i).2))
      k a b).trans_eq (mul_comm _ _)) (by norm_num)
  have S : Summable (fun i : Function.support e => ∫ t, ‖F i t‖ ∂domain.restrict J) :=
    (((h.subtype _).mul_right (w^(1-q))).mul_left 2).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _) u
  have z : (∑' i : Function.support e, e i) = ∑' i, e i :=
    tsum_subtype_eq_of_support_subset Subset.rfl
  have H (t : ℝ) := (SpectrumCount.expansion p t).sub
      ((p.subtype (fun i => i ∈ Function.support e)).hasSum)
  have hs (t : ℝ) : Summable (fun i : Function.support e => F i t) := by
    simpa [F,Real.norm_eq_abs] using (H t).summable.norm
  have point (t : ℝ) : ‖centered e t‖ ≤ ∑' i : Function.support e, F i t := by
    have X := H t
    change HasSum (fun i : Function.support e => mark (e i) t-e i)
      (count e t - ∑' i : Function.support e, e i) at X
    rw [z] at X
    rw [centered,SpectrumCount.density,← Complex.ofReal_sub,Complex.norm_real]
    exact X.norm_le_of_bounded (hs t).hasSum (fun i => by simp [F,Real.norm_eq_abs])
  have maj (t : ℝ) : (∑' i : Function.support e, F i t) ≤ count e t + ∑' i, e i := by
    have A := (SpectrumCount.expansion p t).add
      ((p.subtype (fun i => i ∈ Function.support e)).hasSum)
    change HasSum (fun i : Function.support e => mark (e i) t+e i)
      (count e t + ∑' i : Function.support e, e i) at A
    rw [← z,← A.tsum_eq]
    apply (hs t).tsum_le_tsum _ A.summable
    intro i
    have x := abs_sub (mark (e i) t) (e i)
    rw [abs_of_nonneg (mark_bounds (e i) t).1,abs_of_nonneg (v i).1] at x
    exact x
  have W := integral_tsum_of_summable_integral_norm m S
  have int : Integrable (fun t => ∑' i : Function.support e, F i t) (domain.restrict J) := by
    apply Integrable.mono' ((LevelCount.integrable p (fun i => (v i).1)).integrableOn.add
      (integrable_const (∑' i, e i))).integrableOn
    · apply Measurable.aestronglyMeasurable
      apply Measurable.tsum
      intro i
      have w : Measurable (mark (e i)) := measurable_const.indicator measurableSet_Ioo
      have T : Measurable (fun t => mark (e i) t-e i) := w.sub measurable_const
      simpa only [F,Real.norm_eq_abs] using T.norm
    · exact ae_of_all _ fun t => by
        rw [Real.norm_of_nonneg (tsum_nonneg (fun i => abs_nonneg _))]
        exact maj t
  refine (integral_mono (centered_integrable p fun i => (v i).1).norm.integrableOn int point).trans ?_
  rw [← W, ← tsum_subtype_eq_of_support_subset (s:=Function.support e)
    (f:=fun i => min (e i) (1-e i)^q)
      (by intro i hi n; exact hi (by simp [n,Real.zero_rpow a.ne']))]
  rw [mul_assoc,← tsum_mul_right,← tsum_mul_left]
  have Z : Summable (fun i : Function.support e =>
      2*(min (e i) (1-e i)^q*w^(1-q))) := ((h.subtype _).mul_right _).mul_left _
  exact (Z.of_nonneg_of_le (fun i => integral_nonneg fun t => abs_nonneg _)
    (fun i => by simpa [F,Real.norm_eq_abs] using u i)).tsum_le_tsum
    (fun i => by simpa [F,Real.norm_eq_abs] using u i) Z

theorem centered_tails {q : ℝ} (p : Summable e) (v : ∀ i, e i ∈ Icc (0:ℝ) 1)
    (a : 0 < q) (b : q ≤ 1) (h : Summable (fun i => min (e i) (1-e i)^q)) :
    Tails domain (centered e) q (2*(∑' i, min (e i) (1-e i)^q)) := by
  refine ⟨ae_restrict_mem measurableSet_Ioo,(SpectrumCount.density_measurable p).sub measurable_const,
    centered_integrable p (fun i => (v i).1),?_,?_⟩
  · intro w k
    simpa only [zero_add] using centered_local p v a b h (l:=0) k.1
  intro w k
  simpa only [sub_add_cancel] using centered_local p v a b h (l:=1-w) k.1

/-- The smaller distance of an eigenvalue to the endpoints is controlled
by low-order Rényi entropy. -/
theorem entropy_dominates {x q : ℝ} (p : q ∈ Ioo (0:ℝ) 1)
    (v : x ∈ Icc (0:ℝ) 1) : (min x (1-x))^q ≤ 8*Renyi.entropy (q/2) x := by
  let a := min x (1-x)
  let β := q/2
  have b : 0 < β := half_pos p.1
  have b' : β < 1/2 := by unfold β; linarith [p.2]
  have w : a ∈ Icc (0:ℝ) (1/2) := by
    refine ⟨le_min v.1 (sub_nonneg.mpr v.2),?_⟩
    by_contra! h
    obtain ⟨j,k⟩ := lt_min_iff.mp h
    linarith
  have A : a ∈ Icc (0:ℝ) 1 := ⟨w.1,w.2.trans (by norm_num)⟩
  have reflect : Renyi.entropy β x = Renyi.entropy β a := by
    rcases min_choice x (1-x) with h|h
    · change a = x at h
      rw [h]
    change a = 1-x at h
    rw [h,Renyi.reflect]
  change a^q ≤ _
  rw [← show β = q/2 from rfl,reflect]
  have S : Real.sqrt a ≤ 3/4 := by
    nlinarith only [Real.sq_sqrt w.1,w.2,Real.sqrt_nonneg a]
  have H : a ≤ (3/4)*a^β := by
    calc
      a = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt w.1).symm
      _ ≤ (3/4)*Real.sqrt a := mul_le_mul_of_nonneg_right S (Real.sqrt_nonneg _)
      _ ≤ (3/4)*a^β := by
        rw [Real.sqrt_eq_rpow]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rcases w.1.eq_or_lt with h|h
        · rw [← h,Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0),Real.zero_rpow b.ne']
        exact Real.rpow_le_rpow_of_exponent_ge h A.2 b'.le
  let u := a^β+(1-a)^β
  have C : 1+a^β/4 ≤ u := by
    have V := Real.self_le_rpow_of_le_one (sub_nonneg.mpr A.2) (by linarith [A.1] : 1-a ≤ 1)
      (by linarith : β ≤ 1)
    unfold u
    linarith
  have U : 1 ≤ u := le_trans (le_add_of_nonneg_right
    (div_nonneg (Real.rpow_nonneg w.1 _) (by norm_num))) C
  have V : u ≤ 2 := by
    unfold u
    have z := Real.rpow_le_one A.1 A.2 b.le
    have y := Real.rpow_le_one (sub_nonneg.mpr A.2) (by linarith [A.1] : 1-a ≤ 1) b.le
    linarith
  have up := zero_lt_one.trans_le U
  have L : a^β/8 ≤ Real.log u := by
    have h := Real.one_sub_inv_le_log_of_pos up
    have K : a^β/8 ≤ 1-u⁻¹ := by
      rw [← mul_le_mul_iff_left₀ up,sub_mul,one_mul,inv_mul_cancel₀ up.ne']
      have z := mul_le_mul_of_nonneg_right V (div_nonneg (Real.rpow_nonneg w.1 β) (by norm_num : (0:ℝ) ≤ 8))
      linarith
    exact K.trans h
  have d : 0 < 1-β := by linarith
  have j : Real.log u ≤ Real.log u/(1-β) := by
    rw [le_div_iff₀ d]
    nlinarith only [Real.log_nonneg U,b.le]
  have E : a^q ≤ a^β := by
    rcases w.1.eq_or_lt with h|h
    · rw [← h,Real.zero_rpow p.1.ne',Real.zero_rpow b.ne']
    exact Real.rpow_le_rpow_of_exponent_ge h A.2 (by unfold β; linarith [p.1])
  rw [Renyi.entropy,ite_eq_right (by linarith : β ≠ 1)]
  change a^q ≤ 8*(Real.log u/(1-β))
  linarith

private def oneLevel (_ : Unit) : ℝ := 1

private theorem unitSummable (f : Unit → ℝ) : Summable f :=
  (hasSum_sum_of_ne_finset_zero (s:=Finset.univ) (by simp : ∀ i ∉ (Finset.univ : Finset Unit), f i = 0)).summable

private theorem oneLight : SpectrumCount.Light oneLevel := by
  intro q _
  exact unitSummable _

private theorem oneFinite {f : ℝ → ℝ} (h : SpectrumTrace.Finite oneLevel f) :
    Integrable (fun t => Complex.ofReal (deriv f t)) domain := by
  apply h.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t k
  have z : SpectrumCount.density oneLevel t = 1 := by
    simp [SpectrumCount.density,count,oneLevel,mark,k]
  rw [z,mul_one]

private theorem centered_coefficient {f : ℝ → ℝ} (p : Summable e)
    (v : ∀ i, e i ∈ Icc (0:ℝ) 1) (g : SpectrumTrace.Test f)
    (h : SpectrumTrace.Finite e f) (one : SpectrumTrace.Finite oneLevel f) :
    coefficient domain (centered e) f =
      (↑(∑' i, f (e i)) : ℂ) - (↑(∑' i, e i) : ℂ) * (f 1 : ℂ) := by
  have k := oneFinite one
  have Q := SpectrumTrace.evaluate (e:=oneLevel) (unitSummable _)
    (fun _ => by simp [oneLevel]) g one
  have eq : (∫ t, Complex.ofReal (deriv f t) ∂domain) = (f 1 : ℂ) := by
    rw [← show coefficient domain (SpectrumCount.density oneLevel) f = (f 1 : ℂ) by
      simpa [oneLevel] using Q]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t l
    have z : SpectrumCount.density oneLevel t = 1 := by
      simp [SpectrumCount.density,count,oneLevel,mark,l]
    simp [z]
  have d : Integrable (fun t => Complex.ofReal (deriv f t) * SpectrumCount.density e t) domain := h
  unfold coefficient centered
  simp_rw [mul_sub]
  rw [integral_sub d (k.mul_const _),integral_mul_const,eq]
  rw [← SpectrumTrace.evaluate p v g h,mul_comm (↑(f 1) : ℂ)]
  rfl

theorem centered_resolvent {z : ℝ} (p : Summable e) (v : ∀ i, e i ∈ Icc (0:ℝ) 1)
    (l : -1 < z) :
    coefficient domain (centered e) (RealResolvent.test z) =
      (↑(∑' i, RealResolvent.test z (e i)) : ℂ) - (↑(∑' i, e i) : ℂ) *
        ((RealResolvent.test z 1 : ℝ) : ℂ) :=
  centered_coefficient p v (TraceTests.resolvent l)
    (LogResolvent.test_finite (TraceTests.ordinary p v) l)
    (LogResolvent.test_finite (TraceTests.ordinary (e:=oneLevel) (unitSummable _)
      (fun _ => by simp [oneLevel])) l)

theorem centered_variance (p : Summable e) (v : ∀ i, e i ∈ Icc (0:ℝ) 1) :
    coefficient domain (centered e) VarianceResolvent.variance =
      (↑(∑' i, VarianceResolvent.variance (e i)) : ℂ) := by
  rw [centered_coefficient p v TraceTests.variance
    (VarianceResolvent.finite (TraceTests.ordinary p v))
    (VarianceResolvent.finite (TraceTests.ordinary (e:=oneLevel) (unitSummable _)
      (fun _ => by simp [oneLevel])))]
  simp [VarianceResolvent.variance]

theorem centered_entropy {α : ℝ} (p : Summable e) (v : ∀ i, e i ∈ Icc (0:ℝ) 1)
    (a : SpectrumCount.Light e) (h : 0 < α) :
    coefficient domain (centered e) (Renyi.entropy α) =
      (↑(∑' i, Renyi.entropy α (e i)) : ℂ) := by
  rw [centered_coefficient p v (TraceTests.entropy h)
    (SpectrumCount.derivative p (fun i => (v i).1) a h)
    (SpectrumCount.derivative (e:=oneLevel) (unitSummable _) (fun _ => by simp [oneLevel])
      oneLight h)]
  simp [Renyi.entropy,Real.zero_rpow h.ne']

end Continuum.IntervalDensity
