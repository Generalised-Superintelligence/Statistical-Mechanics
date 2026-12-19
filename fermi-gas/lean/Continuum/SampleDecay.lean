module

public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.PSeries

/-!
# Linear weights and positive powers of samples of a Schwartz function
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Asymptotics
open scoped ENNReal FourierTransform SchwartzMap
namespace Continuum.SampleDecay

variable {q L : ℝ}

theorem integer {n : ℤ} (h : n ≠ 0) : 1 ≤ |(n:ℝ)| := by
  exact_mod_cast Int.one_le_abs h

theorem compare {x y C : ℝ} (p : 0 < q) (l : 0 ≤ L) (v : 1 ≤ x) (w : 0 ≤ y)
    (c : 0 < C) (h : y ≤ C*x^(-3/q)) :
    y^q * (1+L*x) ≤ C^q*(1+L)*x^(-(2:ℝ)) := by
  have e : 0 < x := by linarith
  calc
    _ ≤ (C*x^(-3/q))^q * ((1+L)*x) := mul_le_mul (Real.rpow_le_rpow w h p.le)
      (by linarith) (by positivity) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow c.le (by positivity),← Real.rpow_mul e.le,div_mul_cancel₀ _ p.ne']
      have a : x^(-(3:ℝ))*x = x^(-(2:ℝ)) := by
        simpa using (Real.rpow_add_one (x := x) (y := (-3:ℝ)) e.ne').symm.trans
          (congrArg (fun z : ℝ => x^z) (by norm_num : (-3:ℝ)+1 = -2))
      rw [← a]
      ring

theorem weighted (f : 𝓢(ℝ, ℂ)) (p : 0 < q) (l : 0 ≤ L) :
    Summable fun n : ℤ => ‖f n‖^q * (1+L*|(n:ℝ)|) := by
  obtain ⟨C,c,u⟩ := ((f.isBigO_cocompact_rpow (-3/q)).comp_tendsto
    Int.tendsto_coe_cofinite).exists_pos
  refine ((Real.summable_abs_int_rpow one_lt_two).mul_left (C^q*(1+L))).of_norm_bounded_eventually ?_
  filter_upwards [u.bound,show ∀ᶠ n : ℤ in cofinite, n ≠ 0 from
    (Set.finite_singleton (0:ℤ)).compl_mem_cofinite] with n h a
  rw [Real.norm_of_nonneg (by positivity)]
  apply compare p l (integer a) (norm_nonneg _) c
  simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg
    (Real.rpow_nonneg (abs_nonneg _) _)] using h

theorem absolute (f : 𝓢(ℝ, ℂ)) : Summable fun n : ℤ => ‖f n‖ := by
  simpa only [Real.rpow_one,zero_mul,add_zero,mul_one] using weighted f zero_lt_one (le_refl 0)

theorem periodize (f : 𝓢(ℝ, ℂ)) (b : ∀ x : ℝ, 1/2 ≤ |x| → f x = 0)
    {t : ℝ} (p : |t| ≤ 1/4) :
    HasSum (fun n : ℤ => 𝓕 f n * fourier n (t : UnitAddCircle)) (f t) := by
  have d : (∑' n : ℤ, f (t+n)) = f t := by
    rw [tsum_eq_single (0:ℤ),Int.cast_zero,add_zero]
    intro n h
    apply b
    linarith [integer h,abs_sub_abs_le_abs_sub (n:ℝ) (-t),abs_neg t,
      show |(n:ℝ)-(-t)| = |t+n| by rw [sub_neg_eq_add,add_comm]]
  rw [← d,SchwartzMap.tsum_eq_tsum_fourier]
  apply Summable.hasSum
  refine (absolute (𝓕 f)).of_norm_bounded fun i => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) ((ContinuousMap.norm_coe_le_norm _ _).trans
    (fourier_norm i).le)

end Continuum.SampleDecay
