module

public import Dipolar.EdgeMean

/-!
# Logarithmic moments of the central edge measure

At the zero transverse frequency r = exp(−4πx). The kth logarithmic
moment with an extra edge power is a gamma integral. A real power is
needed here since the natural dilation in the tail test is h + 1/2.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open Dipolar.PhysicalMix Dipolar.ZeroMode Dipolar.EdgeMean

namespace Dipolar.LogMoment

def point (n : ℝ) (k : ℕ) (r : ℝ) :=
  2 * exp (-(n-1) * (-log r)) * (-log r)^k / k.factorial

def factor (k : ℕ) := 2 * (4*π)^k / (Wave.scale * k.factorial)

theorem bounded (k : ℕ) {n : ℝ} (a : 2 ≤ n) :
    Integrable (weighted (point n k)) (law false) := by
  apply EdgeMean.bounded (b:=2) (by unfold point;fun_prop)
  intro r p q
  have t := neg_nonneg.mpr (log_nonpos p.le q.le)
  have z := pow_div_factorial_le_exp (-log r) t k
  refine ⟨by unfold point;positivity,?_⟩
  rw [point,mul_div_assoc,mul_assoc]
  apply mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 2)
  refine (mul_le_mul_of_nonneg_left z (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_one_iff]
  nlinarith

theorem fiber (n : ℝ) (k : ℕ) (x : ℝ) :
    (∫ j : ℤ, (central ∩ region false).indicator (weighted (point n k)) (x,j) ∂Measure.count) =
      (Ioi (0:ℝ)).indicator (fun y => factor k * (y^(k+1) * exp (-(4*π*n*y)))) x := by
  have a (j : ℤ) : (central ∩ region false).indicator (weighted (point n k)) (x,j) =
      ({0} : Set ℤ).indicator
        (fun _ => (Ioi (0:ℝ)).indicator (fun y => factor k * (y^(k+1) * exp (-(4*π*n*y)))) x)
        j := by
    by_cases b : j = 0
    · subst j
      by_cases c : 0 < x
      · have u : (x,(0:ℤ)) ∈ central ∩ region false := by
          simp [central,region,other,Periodization.shift,c]
        rw [indicator_of_mem u,indicator_of_mem (mem_singleton _),indicator_of_mem c]
        have e : ratio false (x,0) = exp (-(4*π*x)) := by
          rw [ratio]
          apply congrArg Real.exp
          simp only [other,Periodization.shift,Bool.false_eq_true,ite_false,Int.cast_zero,add_zero]
          ring
        rw [weighted,e,point,log_exp,neg_neg,amplitude,density,
          show other false (x,0) = x by simp [other,Periodization.shift],Wave.pulse,
          mul_mul_mul_comm,Real.mul_self_sqrt c.le,← exp_add]
        simp only [mul_one]
        have m : exp (-(4*π*n*x)) = exp (-(2*π*1)*x + -(2*π*1)*x) *
            exp (-(n-1) * (4*π*x)) := by
          rw [← exp_add]
          congr 1
          ring
        rw [m,factor,mul_pow,pow_succ]
        ring_nf
      · simp [central,region,c]
    · simp [central,b]
  simp_rw [a]
  rw [integral_indicator (measurableSet_singleton _)]
  simp only [integral_const,measureReal_def,Measure.restrict_apply MeasurableSet.univ,
    univ_inter,Measure.count_singleton,ENNReal.toReal_one,one_smul]

theorem gamma (k : ℕ) {n : ℝ} (p : 0 < n) :
    (∫ x : ℝ in Ioi 0, x^(k+1) * exp (-(4*π*n*x))) =
      (1/(4*π*n))^(k+2) * ((k+1).factorial:ℝ) := by
  have e := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (by positivity : 0 < ((k+1:ℕ):ℝ)+1) (by positivity : 0 < 4*π*n)
  simp only [add_sub_cancel_right,rpow_natCast,Gamma_nat_eq_factorial] at e
  rw [← Nat.cast_succ,rpow_natCast] at e
  exact e

theorem value (k : ℕ) {n : ℝ} (a : 2 ≤ n) :
    HasMoment (point n k) (4*((k:ℝ)+1) / n^(k+2)) := by
  have h : IntegrableOn (weighted (point n k)) central (law false) :=
    (bounded k a).integrableOn
  refine ⟨h,?_⟩
  change (∫ p in central, weighted (point n k) p ∂law false) = _
  unfold law at h ⊢
  unfold IntegrableOn at h
  rw [Measure.restrict_restrict measurable] at h ⊢
  change IntegrableOn (weighted (point n k)) (central ∩ region false) base at h
  have m := measurable.inter (region_measurable false)
  rw [← integral_indicator m,base,integral_prod _ (h.integrable_indicator m)]
  simp_rw [fiber]
  rw [integral_indicator measurableSet_Ioi,integral_const_mul,gamma k (show 0 < n by linarith)]
  have p : 0 < n := by linarith
  rw [factor,Wave.scale,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
    div_pow,one_pow,mul_pow (4*π),pow_add (4*π)]
  field_simp
  ring

end Dipolar.LogMoment
