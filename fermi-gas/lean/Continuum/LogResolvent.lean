module

public import Continuum.RealResolvent

/-!
# From logarithmic determinants to real resolvents by a finite difference
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open Continuum.EndpointShift (Tails)
open Continuum.ShiftIntegral (coefficient)
open Continuum.RealResolvent (price test)
namespace Continuum.LogResolvent

def ell (z t : ℝ) := Real.log (1+z*t)
variable {μ : Measure ℝ} {g : ℝ → ℂ} {q M z t h : ℝ}

theorem unit (a : -1 < z) : 1 ≤ price z := by
  have k : 0 < 1+z := by linarith
  unfold price
  exact (le_add_of_nonneg_right (abs_nonneg z)).trans (le_add_of_nonneg_right (by positivity))

theorem inverse (a : -1 < z) (p : t ∈ Ioo (0:ℝ) 1) :
    (1+z*t)⁻¹ ≤ price z := by
  rcases le_total 0 z with l|l
  · exact (inv_le_one_of_one_le₀
      (le_add_of_nonneg_right (mul_nonneg l p.1.le))).trans (unit a)
  have k : 0 < 1+z := by linarith
  have d : 1+z ≤ 1+z*t := by nlinarith [p.2]
  exact (inv_anti₀ k d).trans (le_add_of_nonneg_left (by positivity : (0:ℝ) ≤ 1+|z|))

theorem move (a : -1 < z) (s : h ∈ Ioc (0:ℝ) 1) :
    price (z+h) ≤ 2*price z := by
  have k : 0 < 1+z := by linarith
  have w : (1+(z+h))⁻¹ ≤ (1+z)⁻¹ := by
    exact inv_anti₀ k (by linarith [s.1])
  have r := abs_add_le z h
  rw [abs_of_pos s.1] at r
  have j := unit a
  unfold price at *
  linarith [s.2]

theorem derivative (a : -1 < z) (p : t ∈ Ioo (0:ℝ) 1) :
    deriv (ell z) t = z/(1+z*t) := by
  have c := RealResolvent.positive a p
  have r := (((hasDerivAt_id' t).const_mul z).const_add 1).log c.ne'
  rw [mul_one] at r
  exact r.deriv

theorem residual (a : -1 < z) (p : t ∈ Ioo (0:ℝ) 1) (j : 0 < h) :
    deriv (test z) t - (deriv (ell (z+h)) t - deriv (ell z) t)/h =
      h*t*(1+z*t)⁻¹^2*(1+(z+h)*t)⁻¹ := by
  have w : -1 < z+h := by linarith
  rw [RealResolvent.derivative a p,derivative w p,derivative a p]
  have i := (RealResolvent.positive a p).ne'
  have b := (RealResolvent.positive w p).ne'
  generalize hu : 1 + z*t = u at i ⊢
  generalize hv : 1 + (z+h)*t = v at b ⊢
  field_simp
  rw [← hu,← hv]
  ring

theorem error (a : -1 < z) (p : t ∈ Ioo (0:ℝ) 1) (j : 0 < h) :
    |deriv (test z) t - (deriv (ell (z+h)) t - deriv (ell z) t)/h| ≤ h*price z^3 := by
  have w : -1 < z+h := by linarith
  have i := RealResolvent.positive a p
  have l := RealResolvent.positive w p
  have b := p.1
  have v := inverse a p
  have e := (inv_anti₀ i (show 1+z*t ≤ 1+(z+h)*t by nlinarith)).trans v
  rw [residual a p j,abs_of_nonneg (by positivity),pow_succ (price z) 2,← mul_assoc]
  exact mul_le_mul (mul_le_mul (mul_le_of_le_one_right j.le p.2.le)
    (pow_le_pow_left₀ (by positivity) v _) (by positivity) j.le) e (by positivity) (by positivity)

theorem mass (e : Tails μ g q M) : (∫ t, ‖g t‖ ∂μ) ≤ M := by
  have u : Icc (0:ℝ) 1 =ᵐ[μ] univ := by
    filter_upwards [e.supported] with x k
    exact ⟨fun _ => trivial,fun _ => Ioo_subset_Icc_self k⟩
  have x := e.left 1 ⟨zero_lt_one,le_rfl⟩
  rwa [Real.one_rpow,mul_one,setIntegral_congr_set u,setIntegral_univ] at x

theorem finite {f : ℝ → ℝ} {C : ℝ} (e : Tails μ g q M)
    (h : ∀ t ∈ Ioo (0:ℝ) 1, |deriv f t| ≤ C) :
    Integrable (fun t => Complex.ofReal (deriv f t) * g t) μ := by
  refine (e.integrable.norm.const_mul C).mono'
    ((Complex.continuous_ofReal.measurable.comp (measurable_deriv f)).mul
      e.measurable).aestronglyMeasurable ?_
  filter_upwards [e.supported] with t k
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h _ k) (norm_nonneg _)

theorem log_finite (e : Tails μ g q M) (a : -1 < z) :
    Integrable (fun t => Complex.ofReal (deriv (ell z) t) * g t) μ := by
  refine finite (C := |z| * price z) e ?_
  intro t k
  rw [derivative a k,abs_div,abs_of_pos (RealResolvent.positive a k),div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inverse a k) (abs_nonneg _)

theorem test_finite (e : Tails μ g q M) (a : -1 < z) :
    Integrable (fun t => Complex.ofReal (deriv (test z) t) * g t) μ := by
  refine finite (C := price z^2) e ?_
  intro t k
  have d := RealResolvent.positive a k
  rw [RealResolvent.derivative a k,abs_of_pos (by positivity),one_div,← inv_pow]
  exact pow_le_pow_left₀ (by positivity) (inverse a k) _

theorem approximation (e : Tails μ g q M) (a : -1 < z) (j : 0 < h) :
    ‖coefficient μ g (test z) -
      (coefficient μ g (ell (z+h))-coefficient μ g (ell z))/(h:ℂ)‖ ≤
      h * price z^3 * M := by
  have w : -1 < z+h := by linarith
  have p := log_finite e w
  have r := log_finite e a
  rw [coefficient,coefficient,coefficient,← integral_sub p r,← integral_div,
    ← integral_sub (test_finite e a) ((p.sub' r).div_const (h:ℂ))]
  have b := zero_lt_one.trans_le (unit a)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass e)
    (by positivity : 0 ≤ h * price z^3))
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (e.integrable.norm.const_mul _)
  filter_upwards [e.supported] with t k
  rw [← sub_mul,mul_div_right_comm,← sub_mul,← Complex.ofReal_sub,← Complex.ofReal_div,
    ← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (error a k j) (norm_nonneg _)

theorem transfer {r k m A : ℝ} (e : Tails μ g q M) (a : -1 < z)
    (b : 1 ≤ r) (p : 0 < k) (l : 0 ≤ m) (c : 0 ≤ A) (u : 0 ≤ M)
    (d : ∀ x : ℝ, -1 < x → ‖coefficient μ g (ell x)‖ ≤ A*r^(-k)*price x^m) :
    ‖coefficient μ g (test z)‖ ≤
      (M + A*(2^m+1)) * r^(-(k/2)) * price z^(m+3) := by
  let s := r^(-(k/2))
  have rp := zero_lt_one.trans_le b
  have i : 0 < s := Real.rpow_pos_of_pos rp _
  have v : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos b (by linarith)
  have w : -1 < z+s := by linarith
  have f : r^(-k) = s^2 := by
    rw [← Real.rpow_two]
    unfold s
    rw [← Real.rpow_mul rp.le,show -(k/2)*2 = -k by ring]
  have j := unit a
  have y := zero_lt_one.trans_le j
  have t : price z ^ (3:ℕ) ≤ price z ^ (m+3) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le j (by norm_num; linarith)
  have o := (d _ w).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (zero_le_one.trans (unit w)) (move a ⟨i,v⟩) l)
    (by positivity))
  rw [Real.mul_rpow (by norm_num) y.le] at o
  have ne : ‖(coefficient μ g (ell (z+s))-coefficient μ g (ell z))/(s:ℂ)‖ ≤
      A*(2^m+1)*s*price z^(m+3) := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg i.le]
    refine (div_le_div_of_nonneg_right ((norm_sub_le ..).trans (add_le_add o (d _ a)))
      i.le).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le j (by linarith : m ≤ m+3)) (by positivity))
    rw [f,div_le_iff₀ i]
    exact le_of_eq (by ring)
  have r' := approximation e a i
  have x := (norm_le_norm_sub_add _ _).trans (add_le_add r' ne)
  refine x.trans ?_
  change _ ≤ (M+A*(2^m+1))*s*price z^(m+3)
  rw [add_mul,add_mul]
  exact add_le_add_left (by rw [mul_comm _ M,mul_assoc];gcongr) _

end Continuum.LogResolvent
