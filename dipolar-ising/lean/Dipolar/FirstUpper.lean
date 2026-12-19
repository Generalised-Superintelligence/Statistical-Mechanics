module

public import Dipolar.PeriodicLimit

/-!
# An explicit exchange beyond the first stripe crossing

A telescoping tail estimate already suffices to take the threshold
in the periodic theorem to be 2.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Finset Dipolar.FirstKernel
open Dipolar.Periodization (kernel)
open Dipolar.PhysicalMix Dipolar.EdgeConstants
open Dipolar.FirstBand (s)

namespace Dipolar.FirstUpper

theorem term_tail (i : ℕ) :
    term false (i+2) ≤ 1/((i:ℝ)+2)^2 - 1/((↑(i+1:ℕ):ℝ)+2)^2 := by
  have l : ((i:ℝ)+2)^3 ≤ √((1+((i:ℝ)+2)^2)^3) := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (by linarith) 3
  rw [term_eq,ExactPowers.radical]
  simp only [sign,Bool.false_eq_true,ite_false,one_pow,one_mul]
  push_cast
  refine (one_div_le_one_div_of_le (by positivity) l).trans ?_
  field_simp
  linarith only [show (0:ℝ) ≤ i by positivity,sq_nonneg (i:ℝ)]

theorem first_kernel : kernel false 1 ≤ 23/10 := by
  obtain ⟨w,r⟩ := transverse false
  have h : Summable (fun i => term false (i+2)) := (summable_nat_add_iff 2).mpr w
  have b : ∑' i, term false (i+2) ≤ 1/4 := by
    apply h.tsum_le_of_sum_range_le
    intro n
    refine (sum_le_sum (fun i _ => term_tail i)).trans ?_
    rw [sum_range_sub' (fun i : ℕ => 1/((i:ℝ)+2)^2)]
    norm_num
    positivity
  have t : term false 1 ≤ 2/5 := by
    rw [term_eq,ExactPowers.radical]
    norm_num [sign]
    have e := Real.le_sqrt_of_sq_le (by norm_num : (5/2:ℝ)^2 ≤ 8)
    rw [← one_div]
    exact le_trans (one_div_le_one_div_of_le (by norm_num) e) (by norm_num)
  have z : term false 0 = 1 := by norm_num [term,sign,Wave.coefficient]
  have e := w.sum_add_tsum_nat_add 2
  rw [sum_range_succ,sum_range_one] at e
  linarith only [z,r,b,t,e]

theorem slope_bound (r : ℝ) (p : 0 < r) (t : r < 1) : edgeSlope r/2 ≤ 1-r := by
  unfold edgeSlope
  have a : 1 ≤ (1+r)*(1+r^2) := one_le_mul_of_one_le_of_one_le (by linarith) (by nlinarith)
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr t.le)]

theorem second_regime : s 1 < 2 := by
  have j := (term_integrable false 1)
  have h := integral_mono_ae (EdgeMean.slope_int.div_const 2) (EdgeMean.mass.1.sub j)
    (show (fun p => EdgeMean.weighted edgeSlope p / 2) ≤ᵐ[law false]
      (fun p => amplitude false p) - (fun p => amplitude false p * ratio false p ^ 1) by
      filter_upwards [valid false] with p t
      simp only [Pi.sub_apply,pow_one,EdgeMean.weighted]
      linarith only [mul_le_mul_of_nonneg_left (slope_bound _ t.2.1 t.2.2) t.1.le])
  simp only [Pi.sub_apply] at h
  rw [integral_div,integral_sub EdgeMean.mass.1 j,EdgeMean.mass.2,← representation false 1] at h
  have a := KernelBounds.ordinary_lower (show (0:ℝ)<1+1 by norm_num)
  rw [FirstBand.first,EdgeInterpolation.m,EdgeMean.mean]
  push_cast at h
  linarith only [h,a,first_kernel]

end Dipolar.FirstUpper
