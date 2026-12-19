module

public import Dipolar.Diagonal
public import Dipolar.Quadrature
public import Dipolar.SecondPolynomial

/-!
# A uniform lower bound for the axial remainder

Only the central Fourier mode is needed. The price of replacing the
Poisson denominator by a quadratic is a second difference of moments.
This keeps the estimate uniform in the angle and in the stripe width.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Dipolar.HermiteEdge Dipolar.Diagonal Dipolar.ZeroMode
open Dipolar.HermiteWeights (scale scale_ge)
open Dipolar.SecondPolynomial (X)
open Dipolar.EdgeMean (mean weighted)
open Dipolar.PhysicalMix (law amplitude ratio)

namespace Dipolar.FieldMoment

def gap (n : ℝ) := 2/(n+1)^2 - 2/(n+3)^2

def constant (x : ℝ) :=
  (x+1/2)^3 * (5/8*gap (2*x) - gap (3*x) -
    (x+1/2)^2/32 * (gap (2*x) - 2*gap (2*x+1) + gap (2*x+2)))

def minor (h : ℕ) (r : ℝ) :=
  mid h ^ 3 * r^(2*h)*(1-r^2)*(5/8-r^h - mid h ^ 2*(1-r)^2/32)

variable {r t x : ℝ} {h : ℕ}

theorem moment (n : ℕ) :
    HasMoment (fun r => r^n*(1-r^2)) (gap n) := by
  have a := (power n).add ((power (n+2)).smul (-1))
  convert a using 1
  · ext
    rw [pow_add]
    ring
  · unfold gap
    push_cast
    ring

theorem total (h : ℕ) : HasMoment (minor h) (constant h) := by
  have a := moment (2*h)
  have d := (a.add ((moment (2*h+1)).smul (-2))).add (moment (2*h+2))
  have b := ((((a.smul (5/8)).add ((moment (3*h)).smul (-1))).add
    (d.smul (-(mid h)^2/32))).smul (mid h ^ 3))
  convert b using 1
  · ext r
    unfold minor
    rw [pow_add,pow_add,show 3*h = 2*h+h by omega,pow_add]
    ring
  · unfold constant mid
    push_cast
    ring

set_option maxHeartbeats 2000000 in
theorem budget (a : 10 ≤ x) : 1/5 ≤ constant x := by
  let k := x-10
  have b : 0 ≤ k := sub_nonneg.mpr a
  rw [show x=k+10 by unfold k;ring]
  apply sub_nonneg.mp
  have e : constant (k+10) - 1/5 =
      (231936*k^10 + 24467968*k^9 + 1147088832*k^8 + 31389414016*k^7 +
       553158747504*k^6 + 6522818272384*k^5 + 51658585989252*k^4 +
       267115511000952*k^3 + 836722473163011*k^2 + 1327872133818630*k +
       593069812919415) /
      (46080*(k+11)^2*(k+12)^2*(2*k+23)^2*(2*k+25)^2*(3*k+31)^2) := by
    unfold constant gap
    field_simp
    ring
  rw [e]
  positivity

theorem tangent (p : 0 ≤ t) : (5/8-t)*(1+t)^4 ≤ 1 := by
  nlinarith only [show 0 ≤ t^5 by positivity,
    mul_nonneg (sq_nonneg (t-3/10)) (show 0 ≤ t+6/10 by positivity),
    sq_nonneg (t^2-9/100),sq_nonneg (t-1/3),p,sq_nonneg t]

theorem reciprocal (p : 0 < r) (b : r < 1) (h : ℕ) :
    5/8-r^h ≤ 1/scale h r := by
  have g : 1 ≤ scale h r := scale_ge h p.le
  rw [le_div_iff₀ (by linarith : 0 < scale h r)]
  rcases le_total (5/8-r^h) 0 with n | n
  · exact (mul_nonpos_of_nonpos_of_nonneg n (by linarith : 0 ≤ scale h r)).trans zero_le_one
  apply le_trans _ (tangent (pow_nonneg p.le h))
  apply mul_le_mul_of_nonneg_left _ n
  rw [show 4 = 2+2 by rfl,pow_add]
  unfold scale
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact pow_le_pow_left₀ (by positivity)
    (add_le_add_right (pow_le_pow_of_le_one p.le b.le (by omega)) _) _

theorem denominator {m u : ℝ} (q : 0 ≤ u) (p : 0 ≤ r) (b : r ≤ 1) :
    m^2*(1-m^2*(1-r)^2/32)*((1-r)^2 + 2*r*u) ≤ 2*(4+m^2*u) := by
  nlinarith only [sq_nonneg (m^2*(1-r)^2-16),
      mul_nonneg (sq_nonneg m) (mul_nonneg (sub_nonneg.mpr b) q),
      show 0 ≤ m^4*(1-r)^2*r*u by positivity]

theorem quotient (p : 0 < r) (b : r < 1) (h : ℕ) (x : ℝ) :
    (mid h)^2*(5/8 - r^h - (mid h)^2*(1-r)^2/32) ≤
      2*(4 + (mid h)^2*X x) / (scale h r * (1-2*r*cos x+r^2)) := by
  have g := scale_ge h p.le
  have s : 0 < scale h r := by linarith
  have d := EdgeSeries.denominator p b (cos_le_one x)
  have a := denominator (m := mid h) (SecondPolynomial.range x).1 p.le b.le
  rw [show (1-r)^2 + 2*r*X x = 1-2*r*cos x+r^2 by unfold X;ring] at a
  have z := mul_le_mul_of_nonneg_left (reciprocal p b h) (sq_nonneg (mid h))
  have e : 1/scale h r ≤ (1:ℝ) := (div_le_iff₀ s).mpr (by linarith)
  have v := mul_le_mul_of_nonneg_left e
    (show 0 ≤ (mid h)^4*(1-r)^2 by positivity)
  rw [mul_comm (scale h r),div_mul_eq_div_div,div_eq_mul_one_div (_ / _) (scale h r)]
  rw [div_eq_mul_one_div 1 (scale h r)] at z v
  simp only [one_mul] at z v
  linarith only [z,v,mul_le_mul_of_nonneg_right ((le_div_iff₀ d).mpr a)
    (show 0 ≤ 1/scale h r by positivity)]

theorem pointwise (p : 0 < r) (b : r < 1) (h : ℕ) (x : ℝ) :
    nodes h x * minor h r ≤ mid h * (4+(mid h)^2*X x)*rest h x r := by
  have u : 0 ≤ 1-r^2 := by nlinarith
  have a := nonnegative h x
  have m : 0 ≤ mid h := by unfold mid;positivity
  have e := mul_le_mul_of_nonneg_left (quotient p b h x)
    (show 0 ≤ (r^h)^2 * (1-r^2) * nodes h x * mid h by positivity)
  rw [minor,rest,mul_comm 2 h,pow_mul]
  convert e using 1 <;> ring

theorem uniform (w : 10 ≤ h) (x : ℝ) :
    1/5 * nodes h x ≤ mid h * (4+(mid h)^2*X x) * StripeContact.R h x := by
  let a := mid h * (4+(mid h)^2*X x)
  have k : 0 ≤ a := by
    have t := (SecondPolynomial.range x).1
    unfold a mid
    positivity
  have i : Integrable (weighted (fun r => a * rest h x r)) (law false) := by
    have u := (StripeContact.integrated (by omega : 1 ≤ h) x).1.const_mul a
    unfold weighted
    simpa only [weighted,mul_left_comm a] using u
  have j : mean (fun r => a * rest h x r) = a * StripeContact.R h x := by
    unfold StripeContact.R mean weighted
    rw [← integral_const_mul]
    simp_rw [mul_left_comm a]
  change _ ≤ a * _
  rw [← j]
  refine Quadrature.lower i ⟨_,_,(total h).smul (nodes h x),?_,fun r p b =>
    pointwise p b h x⟩ (fun _ p b => mul_nonneg k (lower h x p b))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (budget (by exact_mod_cast w)) (nonnegative h x)

end Dipolar.FieldMoment
