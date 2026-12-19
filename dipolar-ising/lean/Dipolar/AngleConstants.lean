module

public import Dipolar.AngularMoments

/-!
# Two lower polynomials on the ordinary edge

The residual numerators have nonnegative Bernstein coefficients.
The ordinary central measure integrates each monomial exactly.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory
open Dipolar.PhysicalMix Dipolar.ZeroMode Dipolar.EdgeConstants
namespace Dipolar.AngleConstants

variable {r : ℝ}

def first (r : ℝ) :=
  -1 + 7999999*r - 16000001*r^2 - 20001*r^3 + 15719999*r^4
    + 11919999*r^5 - 50920001*r^6 + 44299999*r^7 - 13000001*r^8

set_option maxHeartbeats 1500000 in
theorem first_le (p : 0 ≤ r) (u : r ≤ 1) :
    first r / 1000000 ≤ curve r := by
  have h := sub_nonneg.mpr u
  rw [curve,div_le_div_iff₀ (by norm_num) (positive p),← sub_nonneg]
  have e : 8*r*(1-r)*1000000 - first r * denom r =
      1*(1-r)^13 + 15*r*(1-r)^12 + 106*r^2*(1-r)^11 +
      20468*r^3*(1-r)^10 + 501442*r^4*(1-r)^9 + 3278*r^5*(1-r)^8 +
      5664*r^6*(1-r)^7 + 5167548*r^7*(1-r)^6 + 4007785*r^8*(1-r)^5 +
      6174*r^9*(1-r)^4 + 3696*r^10*(1-r)^3 + 12321608*r^11*(1-r)^2 +
      468*r^12*(1-r) + 72*r^13 := by unfold first denom; ring
  rw [e]
  positivity

theorem first_moment :
    ∃ a : ℝ, 13465/10000 < a ∧ HasMoment (fun r => first r / 1000000) a := by
  have t := (((((((((constant (-1)).add ((power 1).smul (7999999))).add
    ((power 2).smul (-16000001))).add ((power 3).smul (-20001))).add
    ((power 4).smul (15719999))).add ((power 5).smul (11919999))).add
    ((power 6).smul (-50920001))).add ((power 7).smul (44299999))).add
    ((power 8).smul (-13000001)))
  have h := t.smul (1/1000000)
  simp only [pow_one,neg_mul,← sub_eq_add_neg,one_div,inv_mul_eq_div] at h
  refine ⟨_,?_,h⟩
  norm_num

def second (r : ℝ) :=
  1999999 - 16000001*r + 25999999*r^2 - 336958*r^3 - 17956523*r^4
    - 37902175*r^5 + 116913042*r^6 - 118206523*r^7 + 56086955*r^8
    - 10597827*r^9

set_option maxHeartbeats 1500000 in
theorem second_le (p : 0 ≤ r) (u : r ≤ 1) :
    second r / 1000000 ≤ combo r := by
  have h := sub_nonneg.mpr u
  rw [combo_eq p,div_le_div_iff₀ (by norm_num) (positive p),← sub_nonneg]
  have e : 2*(1-r)*(1-6*r+r^2)*1000000 - second r * denom r =
      1*(1-r)^14 + 16*r*(1-r)^13 + 121*r^2*(1-r)^12 +
      337531*r^3*(1-r)^11 + 1916*r^4*(1-r)^10 + 4755*r^5*(1-r)^9 +
      3182981*r^6*(1-r)^8 + 1557002*r^7*(1-r)^7 + 15892*r^8*(1-r)^6 +
      2623400*r^9*(1-r)^5 + 11923660*r^10*(1-r)^4 + 5864*r^11*(1-r)^3 +
      2384*r^12*(1-r)^2 + 656*r^13*(1-r) + 96*r^14 := by unfold second denom; ring
  rw [e]
  positivity

theorem second_moment :
    ∃ a : ℝ, 4443/10000 < a ∧ HasMoment (fun r => second r / 1000000) a := by
  have t := ((((((((((constant (1999999)).add ((power 1).smul (-16000001))).add
    ((power 2).smul (25999999))).add ((power 3).smul (-336958))).add
    ((power 4).smul (-17956523))).add ((power 5).smul (-37902175))).add
    ((power 6).smul (116913042))).add ((power 7).smul (-118206523))).add
    ((power 8).smul (56086955))).add ((power 9).smul (-10597827)))
  have h := t.smul (1/1000000)
  simp only [pow_one,neg_mul,← sub_eq_add_neg,one_div,inv_mul_eq_div] at h
  refine ⟨_,?_,h⟩
  norm_num

end Dipolar.AngleConstants
