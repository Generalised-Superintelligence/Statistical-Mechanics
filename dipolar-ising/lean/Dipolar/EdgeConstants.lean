module

public import Dipolar.FirstKernel
public import Dipolar.ZeroMode

/-!
# Two rational inequalities at the first stripe crossing

The coefficient c of the Hermite interpolant and the combination
m - 3c/2 have a common denominator. The two polynomial lower bounds
are proved by expanding each residual in the nonnegative basis
r^i (1-r)^(d-i). This avoids transcendental quadrature.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open Dipolar.PhysicalMix Dipolar.ZeroMode
namespace Dipolar.EdgeConstants

def denom (r : ℝ) := (1+r)*(1+r^2)^2
def edgeSlope (r : ℝ) := 2*(1-r)/((1+r)*(1+r^2))
def curve (r : ℝ) := 8*r*(1-r)/denom r
def combo (r : ℝ) := edgeSlope r - 3/2 * curve r

def first (r : ℝ) :=
  80000*r - 165185*r^2 + 25289*r^3 + 155050*r^4 - 99283*r^5

def second (r : ℝ) :=
  2000 - 16000*r + 25397*r^2 + 6029*r^3 - 48618*r^4 + 44559*r^5 - 13368*r^6

variable {r : ℝ}

theorem positive (p : 0 ≤ r) : 0 < denom r := by unfold denom; positivity

theorem at_least (p : 0 ≤ r) : 1 ≤ denom r :=
  one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by nlinarith))

theorem combo_eq (p : 0 ≤ r) :
    combo r = 2*(1-r)*(1-6*r+r^2)/denom r := by
  unfold combo edgeSlope curve denom
  field_simp
  ring

set_option maxHeartbeats 1000000 in
theorem first_le (p : 0 ≤ r) (u : r ≤ 1) : first r / 10000 ≤ curve r := by
  have h := sub_nonneg.mpr u
  rw [curve,div_le_div_iff₀ (by norm_num) (positive p),← sub_nonneg]
  have e : 8*r*(1-r)*10000 - first r * denom r =
      5185*r^2*(1-r)^13 + 47301*r^3*(1-r)^12 + 153213*r^4*(1-r)^11 +
      190412*r^5*(1-r)^10 + 140*r^6*(1-r)^9 + 327*r^7*(1-r)^8 +
      869885*r^8*(1-r)^7 + 2025254*r^9*(1-r)^6 + 1972609*r^10*(1-r)^5 +
      792010*r^11*(1-r)^4 + 212*r^12*(1-r)^3 + 64*r^13*(1-r)^2 +
      87156*r^14*(1-r) + 33032*r^15 := by unfold first denom; ring
  rw [e]
  positivity

set_option maxHeartbeats 1000000 in
theorem second_le (p : 0 ≤ r) (u : r ≤ 1) : second r / 1000 ≤ combo r := by
  have h := sub_nonneg.mpr u
  rw [combo_eq p,div_le_div_iff₀ (by norm_num) (positive p),← sub_nonneg]
  have e : 2*(1-r)*(1-6*r+r^2)*1000 - second r * denom r =
      603*r^2*(1-r)^9 + r^3*(1-r)^8 + 95*r^4*(1-r)^7 + 6496*r^5*(1-r)^6 +
      5649*r^6*(1-r)^5 + 98*r^7*(1-r)^4 + 108*r^8*(1-r)^3 + 13256*r^9*(1-r)^2 +
      36*r^10*(1-r) + 8*r^11 := by unfold second denom; ring
  rw [e]
  positivity

theorem combo_outer (p : 0 ≤ r) (u : r ≤ 1/400) : 19/10 ≤ combo r := by
  rw [combo_eq p,le_div_iff₀ (positive p)]
  have b : denom r ≤ (1+1/400)*(1+(1/400:ℝ)^2)^2 :=
    mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity)
      (by nlinarith) _) (by positivity) (by norm_num)
  have h : (1-1/400)*(1-6/400) ≤ (1-r)*(1-6*r+r^2) :=
    mul_le_mul (by linarith) (by nlinarith) (by norm_num) (by linarith)
  linarith only [b,h]

theorem first_moment :
    ∃ a : ℝ, 133/100 < a ∧ HasMoment (fun r => first r / 10000) a := by
  have t := (((((power 1).smul 80000).add ((power 2).smul (-165185))).add
    ((power 3).smul 25289)).add ((power 4).smul 155050)).add ((power 5).smul (-99283))
  have h := t.smul (1/10000)
  simp only [pow_one,neg_mul,← sub_eq_add_neg,one_div,inv_mul_eq_div] at h
  refine ⟨_,?_,h⟩
  norm_num

theorem second_moment :
    ∃ a : ℝ, 437/1000 < a ∧ HasMoment (fun r => second r / 1000) a := by
  have t := ((((((constant 2000).add ((power 1).smul (-16000))).add
    ((power 2).smul 25397)).add ((power 3).smul 6029)).add
    ((power 4).smul (-48618))).add ((power 5).smul 44559)).add ((power 6).smul (-13368))
  have h := t.smul (1/1000)
  simp only [pow_one,neg_mul,← sub_eq_add_neg,one_div,inv_mul_eq_div] at h
  refine ⟨_,?_,h⟩
  norm_num

end Dipolar.EdgeConstants
