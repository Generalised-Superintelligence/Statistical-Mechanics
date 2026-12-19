module

public import Continuum.Chords
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# An exponential deficit is an average of interval deficits

The interval formula applied to lengths X/a, with X a unit exponential
random variable, recovers Euler's constant and the angular logarithm.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
open Continuum.RayDeficit
namespace Continuum.ExponentialChord

abbrev law : Measure ℝ := (volume.restrict (Ioi 0)).withDensity
  (fun x => ENNReal.ofReal (exp (-x)))

instance : IsFiniteMeasure law :=
  isFiniteMeasure_withDensity_ofReal (integrableOn_exp_neg_Ioi 0).2

def length (a x : ℝ) := if 0 < x then x/a else 1
def rise (a t : ℝ) := 1-exp (-(a*t))
def constant (a : ℝ) := a*(1-eulerMascheroniConstant-log a)

theorem evaluate (f : ℝ → ℝ) :
    (∫ x, f x ∂law) = ∫ x in Ioi (0:ℝ), f x * exp (-x) := by
  rw [law,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top) _]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul,mul_comm]

theorem mass : law.real univ = 1 := by
  have q := evaluate (fun _ => 1)
  simpa only [integral_const,smul_eq_mul,mul_one,one_mul,integral_exp_neg_Ioi_zero] using q

theorem supported : ∀ᵐ x ∂law, 0 < x :=
  (ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi).filter_mono
    (Measure.AbsolutelyContinuous.ae_le (withDensity_absolutelyContinuous _ _))

theorem logarithm : (∫ x, log x ∂law) = -eulerMascheroniConstant := by
  rw [evaluate,eulerMascheroniConstant_eq_neg_integral_log,neg_neg]

theorem log_finite : Integrable log law :=
  Integrable.of_integral_ne_zero (logarithm.trans_ne (neg_ne_zero.mpr
    ((by norm_num : (0:ℝ) < 1/2).trans one_half_lt_eulerMascheroniConstant).ne'))

theorem tail {x : ℝ} (p : 0 ≤ x) : law.real (Ioi x) = exp (-x) := by
  rw [← mul_one (law.real _),← smul_eq_mul,← integral_indicator_const (1:ℝ) measurableSet_Ioi,
    evaluate]
  simp_rw [← indicator_mul_left _ _ (fun x : ℝ => exp (-x)),one_mul]
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict_of_subset (Ioi_subset_Ioi p),
    integral_exp_neg_Ioi]

variable {a : ℝ} (p : 0 < a)
include p

theorem lengths (x : ℝ) : 0 < length a x := by
  unfold length
  split <;> positivity

theorem log_length : (fun x => log (length a x)) =ᵐ[law] (fun x => log x - log a) := by
  filter_upwards [supported] with x h
  rw [length,ite_eq_left h,log_div h.ne' p.ne']

theorem chord :
    finitePart (Chords.deficit law (length a)) 1 = 1-eulerMascheroniConstant-log a := by
  have m : Measurable (length a) := (measurable_id.div_const a).piecewise
    measurableSet_Ioi measurable_const
  have z := log_finite.sub (integrable_const (log a))
  have j : Integrable (fun x => log (length a x)) law := z.congr (log_length p).symm
  have h := Chords.finitePart_eq_integral law m (lengths p) j
  rw [mass,integral_add (integrable_const _) j,integral_congr_ae (log_length p),
    integral_sub log_finite (integrable_const (log a)),logarithm] at h
  simp only [integral_const,mass,one_smul] at h
  exact h.trans (by ring)

theorem mean {t : ℝ} (q : 0 ≤ t) :
    Chords.deficit law (length a) t = a⁻¹ * rise a t := by
  let f := fun x y : ℝ => (Ioi (a*y)).indicator (fun _ => (1:ℝ)) x
  let I := Ioc (0:ℝ) t
  let _ : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr
    (by simp [I,Real.volume_Ioc])
  have j : Integrable (Function.uncurry f) (law.prod (volume.restrict I)) := by
    have h : MeasurableSet {x : ℝ × ℝ | a*x.2 < x.1} := measurableSet_lt (by fun_prop) (by fun_prop)
    exact (integrable_const (1:ℝ)).indicator h
  have z (x : ℝ) (u : 0 < x) : (∫ y in I, f x y) = min t (length a x) := by
    have eq : (fun y => f x y) = (Iio (x/a)).indicator (fun _ => (1:ℝ)) := by
      funext y
      simp only [f,indicator,mem_Iio,mem_Ioi,lt_div_iff₀ p,mul_comm a]
    rw [eq,integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
      setIntegral_const,smul_eq_mul,mul_one,length,ite_eq_left u]
    have r : (Iio (x/a) ∩ I) =ᵐ[volume] Ioc 0 (min t (x/a)) := by
      filter_upwards [show ∀ᵐ y : ℝ, y ≠ x/a by simp [ae_iff]] with y ne
      simp only [I,mem_inter_iff,mem_Iio,mem_Ioc,le_min_iff]
      exact ⟨fun v => ⟨v.2.1,v.2.2,v.1.le⟩,fun v => ⟨lt_of_le_of_ne v.2.2 ne,v.1,v.2.1⟩⟩
    rw [Measure.real,measure_congr r,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal
      (le_min q (by positivity))]
  have w (y : ℝ) (h : y ∈ I) : (∫ x, f x y ∂law) = exp ((-a)*y) := by
    rw [neg_mul,← tail (mul_nonneg p.le h.1.le),← mul_one (law.real _),← smul_eq_mul,
      ← integral_indicator_const (1:ℝ) measurableSet_Ioi]
  rw [Chords.deficit,integral_congr_ae (supported.mono fun x u => (z x u).symm),
    integral_integral_swap j,setIntegral_congr_fun measurableSet_Ioc w,
    ← intervalIntegral.integral_of_le q,intervalIntegral.integral_comp_mul_left exp
      (neg_ne_zero.mpr p.ne'),integral_exp,mul_zero,exp_zero,smul_eq_mul,neg_mul,rise]
  ring

theorem identity :
    finitePart (rise a) a = constant a := by
  rw [constant,← chord p,finitePart_eq_strict_cutoff,finitePart_eq_strict_cutoff,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t h
  beta_reduce
  rw [mean p (le_of_lt h)]
  split <;> field_simp
  ring

omit p in
theorem formula (q : 0 ≤ a) : finitePart (rise a) a = constant a := by
  rcases q.eq_or_lt with h|h
  · simp [← h,finitePart_eq_strict_cutoff,rise,constant]
  exact identity h

omit p in
theorem bounds (q : 0 ≤ a) :
    0 ≤ 1-exp (-a) ∧ 1-exp (-a) ≤ 1 ∧ 1-exp (-a) ≤ a ∧ |1-exp (-a)-a| ≤ a^2 := by
  have e := exp_le_one_iff.mpr (neg_nonpos.mpr q)
  have l := add_one_le_exp (-a)
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp a) (exp_pos (-a)).le
  rw [← exp_add,add_neg_cancel,exp_zero] at h
  refine ⟨by linarith only [e],by linarith only [exp_pos (-a)],by linarith only [l],?_⟩
  rw [abs_of_nonpos (by linarith only [l] : 1-exp (-a)-a ≤ 0)]
  nlinarith only [h,mul_le_mul_of_nonneg_left l q]

omit p in
theorem increasing {b : ℝ} (q : 0 ≤ a) (h : a ≤ b) : exp (-a)-exp (-b) ≤ b-a := by
  have v := (bounds (sub_nonneg.mpr h)).2.2.1
  rw [show exp (-a) - exp (-b) = exp (-a)*(1-exp (-(b-a))) by
    rw [mul_sub,mul_one,← exp_add,show -a + -(b-a) = -b by ring]]
  exact (mul_le_of_le_one_left (bounds (sub_nonneg.mpr h)).1
    (exp_le_one_iff.mpr (neg_nonpos.mpr q))).trans v

omit p in
theorem lipschitz {b : ℝ} (q : 0 ≤ a) (r : 0 ≤ b) :
    |(1-exp (-a))-(1-exp (-b))| ≤ |a-b| := by
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact abs_le.mpr ⟨by linarith only [increasing q h],by
      linarith only [exp_le_exp.mpr (neg_le_neg h),h]⟩
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  exact abs_le.mpr ⟨by linarith only [exp_le_exp.mpr (neg_le_neg h),h],by
    linarith only [increasing r h]⟩

end Continuum.ExponentialChord
