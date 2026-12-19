module

public import Continuum.LogAllowance

/-!
# The variance test follows from two evaluations near the origin
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open Continuum.EndpointShift (Tails)
open Continuum.ShiftIntegral (coefficient)
open Continuum.RealResolvent (price test)
open Continuum.LogResolvent (ell)
open Continuum.LogAllowance (estimate)
namespace Continuum.VarianceResolvent

def variance (t : ℝ) := t*(1-t)

variable {μ : Measure ℝ} {g : ℝ → ℂ} {q M z t h : ℝ}

theorem derivative (t : ℝ) : deriv variance t = 1-2*t := by
  have l := hasDerivAt_id' t
  have h := l.mul (l.const_sub 1)
  exact h.deriv.trans (by ring)

theorem residual (k : t ∈ Ioo (0:ℝ) 1) (p : h ∈ Ioc (0:ℝ) 1) :
    |deriv variance t - deriv (test 0) t -
      (deriv (test h) t - deriv (test 0) t)/h| ≤ 5*h := by
  have a := k.1
  have d := p.1
  have y : 1 ≤ 1+h*t := le_add_of_nonneg_right (by positivity)
  have v : 0 < 1+h*t := zero_lt_one.trans_le y
  rw [derivative,RealResolvent.derivative (by norm_num : (-1:ℝ)<0) k,
    RealResolvent.derivative (by linarith : -1 < h) k]
  have x : 1-2*t-1-(1/(1+h*t)^2-1)/h = -(h*t^2*(3+2*h*t)/(1+h*t)^2) := by
    field_simp
    ring
  rw [zero_mul,add_zero,one_pow,div_one,x,abs_neg,abs_of_pos (by positivity)]
  refine (div_le_self (by positivity) (one_le_pow₀ y)).trans ?_
  have m : t^2 ≤ 1 := pow_le_one₀ a.le k.2.le
  have j : 3+2*h*t ≤ 5 := by nlinarith [mul_le_of_le_one_right d.le k.2.le,p.2]
  rw [mul_comm 5 h]
  exact mul_le_mul (mul_le_of_le_one_right d.le m) j (by positivity) d.le

theorem finite (e : Tails μ g q M) :
    Integrable (fun t => Complex.ofReal (deriv variance t) * g t) μ := by
  refine LogResolvent.finite (C:=1) e ?_
  intro t k
  rw [derivative,abs_le]
  constructor <;> linarith [k.1,k.2]

theorem approximation (e : Tails μ g q M) (p : h ∈ Ioc (0:ℝ) 1) :
    ‖coefficient μ g variance - coefficient μ g (test 0) -
      (coefficient μ g (test h)-coefficient μ g (test 0))/(h:ℂ)‖ ≤ 5*h*M := by
  have j := p.1
  have u := LogResolvent.test_finite e (by norm_num : (-1:ℝ)<0)
  have r := LogResolvent.test_finite e (by linarith : -1<h)
  rw [coefficient,coefficient,coefficient,← integral_sub (finite e) u,
    ← integral_sub r u,← integral_div,← integral_sub ((finite e).sub' u)
      ((r.sub' u).div_const (h:ℂ))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (LogResolvent.mass e)
    (by positivity : 0 ≤ 5*h))
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (e.integrable.norm.const_mul _)
  filter_upwards [e.supported] with t k
  rw [← sub_mul,← sub_mul,mul_div_right_comm,← sub_mul,← Complex.ofReal_sub,
    ← Complex.ofReal_sub,← Complex.ofReal_div,← Complex.ofReal_sub,
    norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (residual k p) (norm_nonneg _)

theorem transfer {r k m A : ℝ} (e : Tails μ g q M)
    (b : 1 ≤ r) (p : 0 < k) (l : 0 ≤ m) (c : 0 ≤ A)
    (d : estimate μ g test k m A r) :
    ‖coefficient μ g variance‖ ≤ (5*M + 3*(A*3^m))*r^(-(k/2)) := by
  let s := r^(-(k/2))
  have rp := zero_lt_one.trans_le b
  have i : 0 < s := Real.rpow_pos_of_pos rp _
  have v : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos b (by linarith)
  have f : r^(-k) = s^2 := by
    rw [← Real.rpow_two]
    unfold s
    rw [← Real.rpow_mul rp.le,show -(k/2)*2 = -k by ring]
  have j (z : ℝ) (h : z ∈ Icc (0:ℝ) 1) :
      ‖coefficient μ g (test z)‖ ≤ A*3^m*s^2 := by
    have u : -1 < z := by linarith [h.1]
    have y : price z ≤ 3 := by
      rw [price,abs_of_nonneg h.1]
      linarith [inv_le_one_of_one_le₀ (le_add_of_nonneg_right h.1 : 1 ≤ 1+z),h.2]
    refine (d z u).trans ?_
    rw [f,mul_right_comm A]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (zero_le_one.trans (LogResolvent.unit u)) y l) c) (sq_nonneg _)
  have t := j 0 (left_mem_Icc.mpr zero_le_one)
  have x := j s ⟨i.le,v⟩
  have k' : ‖(coefficient μ g (test s)-coefficient μ g (test 0))/(s:ℂ)‖ ≤
      2*(A*3^m)*s := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg i.le,div_le_iff₀ i]
    exact (norm_sub_le ..).trans ((add_le_add x t).trans (le_of_eq (by ring)))
  have h := approximation e (show s ∈ Ioc (0:ℝ) 1 from ⟨i,v⟩)
  have o := (norm_le_norm_sub_add _ _).trans (add_le_add h k')
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add o t).trans ?_)
  change _ ≤ (5*M + 3*(A*3^m))*s
  have w : s^2 ≤ s := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ A*3^m)]

theorem reduction {k m A M : ℝ} (u : 0 < k) (v : 0 ≤ m) (a : 0 ≤ A) (l : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {μ : Measure ℝ} {g : ℝ → ℂ} {q r : ℝ}, 1 ≤ r →
      Tails μ g q (M*Real.log (2+r)) →
      (estimate μ g test k m A r ∨ estimate μ g ell k m A r) →
      ‖coefficient μ g variance‖ ≤ K*r^(-(k/8)) := by
  let C := 5*M + 3*((M+A*(2^m+1))*3^(m+3))
  have c : 0 ≤ C := by unfold C; positivity
  refine ⟨C*(3+((k/2/2)/2)⁻¹),by positivity,?_⟩
  intro μ g q r t s e
  have i := LogAllowance.combine u v a l t s e
  have j := transfer (LogAllowance.tail t l s) t (half_pos u) (by linarith)
    (by positivity) i
  have p := LogAllowance.undo t (half_pos (half_pos u)) c j
  rw [show k/8 = k/2/2/2 by ring]
  exact p

end Continuum.VarianceResolvent
