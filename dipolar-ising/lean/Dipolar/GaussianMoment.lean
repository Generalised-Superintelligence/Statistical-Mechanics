module

public import Dipolar.ThetaMinorant

/-!
# Exact integration of polynomial minorants

The Gamma weight of the monomial qⁿ is √n / n². Each square root
bound in the finite certificate is checked by squaring rational numbers.
-/

@[expose] public section
noncomputable section
open Real Filter Topology Dipolar.GaussianProduct Dipolar.GaussianTheta
open Dipolar.PlaneKernel
open MeasureTheory Set
namespace Dipolar.GaussianMoment

def radial (n : ℕ) := √(n:ℝ) / (n:ℝ)^2

theorem value {x : ℝ} (h : 0 < x) : x ^ (-(3/2:ℝ)) = √x/x^2 := by
  rw [sqrt_eq_rpow,← Real.rpow_two,← Real.rpow_sub h]
  norm_num

structure Moment (f : ℝ → ℝ) (v : ℝ) : Prop where
  finite : IntegrableOn (fun t => density t * f (exp (-t))) (Ioi 0)
  integral : (∫ t in Ioi 0, density t * f (exp (-t))) = v

theorem monomial {n : ℕ} (h : 0 < n) : Moment (fun q => q^n) (radial n) := by
  have p : 0 < (n:ℝ) := by exact_mod_cast h
  have e (t : ℝ) : exp (-t)^n = exp (-((n:ℝ)*t)) := by rw [← exp_nat_mul,mul_neg]
  constructor
  · simp_rw [e]
    have s := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (3:ℝ)/2 - 1)
      (by norm_num) (by norm_num) p
    simpa only [IntegrableOn,density,div_mul_eq_mul_div,rpow_one,neg_mul] using s.div_const gamma
  simp_rw [e,density,div_mul_eq_mul_div]
  rw [integral_div,integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) p,
    gamma,mul_div_cancel_right₀ _ (Gamma_pos_of_pos (by norm_num : (0:ℝ)<3/2)).ne',one_div,
    Real.inv_rpow p.le,← Real.rpow_neg p.le,value p,radial]

variable {f g : ℝ → ℝ} {x y : ℝ}

theorem Moment.add (a : Moment f x) (b : Moment g y) :
    Moment (fun q => f q + g q) (x+y) := by
  constructor
  · simp_rw [mul_add]
    exact a.finite.add b.finite
  simp_rw [mul_add]
  rw [integral_add a.finite b.finite,a.integral,b.integral]

theorem Moment.scale (c : ℝ) (a : Moment f x) :
    Moment (fun q => c * f q) (c*x) := by
  constructor
  · simp_rw [mul_left_comm _ c]
    exact a.finite.const_mul _
  simp_rw [mul_left_comm _ c]
  rw [integral_const_mul,a.integral]

theorem lower {a b : ℝ} (p : a^2 ≤ b) : a ≤ √b :=
  Real.le_sqrt_of_sq_le p

theorem upper {a b : ℝ} (h : 0 ≤ b) (p : a ≤ b^2) : √a ≤ b :=
  Real.sqrt_le_iff.mpr ⟨h,p⟩

end Dipolar.GaussianMoment
