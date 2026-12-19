module

public import Dipolar.Moments
public import Dipolar.ExactPowers
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A rational bound on the line gain

Pair the tail of the transverse series at separation two. A bound on
this single coefficient controls the whole excess first moment because
the staggered measure is supported on ratios below exp(-π).
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter
open Dipolar.Wave Dipolar.Periodization Dipolar.PhysicalMix
open Dipolar.KernelBounds Dipolar.WidthKernel Dipolar.Moments
namespace Dipolar.StaggerBound

def term (n : ℕ) := (-1:ℝ)^n * coefficient 2 n

theorem transverse :
    Summable term ∧ kernel true 2 = 2 * ∑' n, term n - term 0 := by
  let f := fun j : ℤ => mode true j * coefficient 2 j
  have a (n : ℕ) : f n = term n := by simp [f,mode,term]
  have b (n : ℕ) : f (-(n:ℤ)) = term n := by
    rw [← a]
    simp only [f,mode,ite_true,← Real.cos_int_mul_pi,Int.cast_neg,neg_mul,cos_neg,
      coefficient,neg_sq]
  have s : Summable f := mode_sum _ (by norm_num)
  have s₁ : Summable (fun n : ℕ => f n) := s.comp_injective Nat.cast_injective
  have s₂ : Summable (fun n : ℕ => f (-(n:ℤ))) :=
    s.comp_injective (neg_injective.comp Nat.cast_injective)
  have e := Summable.tsum_of_nat_of_neg (f := f) s₁ s₂
  simp_rw [a,b] at e
  refine ⟨s₁.congr a,?_⟩
  change ∑' j, f j = _
  rw [e, two_mul,show f 0 = term 0 by simpa using a 0]

theorem paired : (∑' n : ℕ, term (n+21)) ≤ 0 := by
  let f := fun n => term (n+21)
  have s : Summable f := (summable_nat_add_iff 21).mpr transverse.1
  have e : Summable (fun k : ℕ => f (2*k)) := s.comp_injective (by intro i j h; omega)
  have o : Summable (fun k : ℕ => f (2*k+1)) := s.comp_injective (by
    intro i j h; change 2*i+1 = 2*j+1 at h; omega)
  rw [(HasSum.even_add_odd (f := f) e.hasSum o.hasSum).tsum_eq,← e.tsum_add o]
  refine tsum_nonpos fun n => ?_
  have h : coefficient 2 (2*(n:ℝ)+1+21) ≤ coefficient 2 (2*(n:ℝ)+21) := by
    unfold coefficient
    apply rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
    nlinarith [(Nat.cast_nonneg (α := ℝ) n)]
  norm_num [f,term,pow_add,pow_mul]
  linarith

def transverseTerms : List ExactPowers.Term :=
  [(4,-1), (5,2), (8,-2), (13,2), (20,-2), (29,2), (40,-2), (53,2),
   (68,-2), (85,2), (104,-2), (125,2), (148,-2), (173,2), (200,-2),
   (229,2), (260,-2), (293,2), (328,-2), (365,2), (404,-2)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem truncated : -(6316/1000000:ℝ) < ExactPowers.value transverseTerms := by
  have a : -6316000 < ExactPowers.certificate transverseTerms := by decide +kernel
  have b := ExactPowers.bound transverseTerms
  have c : (-6316000:ℝ) < ExactPowers.certificate transverseTerms := by exact_mod_cast a
  norm_num [ExactPowers.scale] at b
  linarith only [b,c]

set_option maxHeartbeats 1000000 in
theorem truncation : ExactPowers.value transverseTerms =
    term 0 - 2 * ∑ n ∈ Finset.range 21, term n := by
  have e (n : ℕ) : term n = (-1:ℝ)^n * ExactPowers.power (4+n^2) := by
    rw [term,coefficient,ExactPowers.power]
    push_cast
    norm_num
  simp only [e,Finset.sum_range_succ]
  norm_num [ExactPowers.value,transverseTerms]
  ring

theorem second_sharp : kernel true 2 < 6316/1000000 := by
  rw [transverse.2,← transverse.1.sum_add_tsum_nat_add 21]
  linarith only [truncated,truncation,paired]

theorem second : kernel true 2 < 1/100 := by
  linarith only [second_sharp]

theorem exp_bound : exp (-π) ≤ 1/20 := by
  rw [Real.exp_neg, inv_eq_one_div]
  refine one_div_le_one_div_of_le (by norm_num) ?_
  refine le_trans ?_ (exp_le_exp.mpr pi_gt_three.le)
  have h : exp 3 = exp 1 ^ 3 := by simp
  rw [h]
  exact le_trans (by norm_num : (20:ℝ) ≤ 2.7182818283 ^ 3)
    (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 3)

theorem pointwise {a q : ℝ} (ha : 0 < a) (hq : 0 < q) (small : q ≤ 1/20) :
    a / (1-q)^2 - a / (1-q)^2 * profile q 1 ≤ 800/379 * (a*q) := by
  have u : 0 < 1-q := by linarith
  have v : (379:ℝ)/400 ≤ (1-q)^2*(1+q) := by
    nlinarith [pow_nonneg hq.le 3,mul_le_mul_of_nonneg_right small hq.le]
  rw [profile,pow_one]
  have e : a / (1-q)^2 - a / (1-q)^2 * ((1-q)/(1+q)) =
      2*(a*q)/((1-q)^2*(1+q)) := by field_simp; ring
  rw [e,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left v (mul_pos ha hq).le]

theorem integrable : Integrable (weight true) (law true) := by
  apply (lintegral_ofReal_ne_top_iff_integrable (weight_measurable true).aestronglyMeasurable
    ((weighted_valid true).mono fun _ h => h.1.le)).mp
  rw [staggered_mass]
  exact ENNReal.ofReal_ne_top

theorem threshold_eq : threshold = ∫ p, weight true p ∂law true := by
  rw [integral_eq_lintegral_of_nonneg_ae ((weighted_valid true).mono fun _ h => h.1.le)
    integrable.aestronglyMeasurable,staggered_mass,ENNReal.toReal_ofReal threshold_pos.le]

theorem sharp_excess : threshold - D true 1 < 1/75 := by
  have h : threshold - D true 1 ≤ (800/379) * kernel true 2 := by
    have e := representation true 1
    norm_num at e
    have i := PhysicalMix.term_integrable true 1
    simp only [pow_one] at i
    rw [threshold_eq,D,widths,← integral_sub integrable ((data true).integrable 1),e,
      ← integral_const_mul]
    apply integral_mono_ae (integrable.sub ((data true).integrable 1)) (i.const_mul _)
    filter_upwards [valid true,half_gap] with p v h
    exact pointwise v.1 v.2.1 (h.trans exp_bound)
  linarith only [h,second_sharp]

theorem excess : threshold - D true 1 < 1/45 := by
  linarith only [sharp_excess]

end Dipolar.StaggerBound
