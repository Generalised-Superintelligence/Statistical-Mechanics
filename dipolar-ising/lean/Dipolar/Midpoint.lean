module

public import Dipolar.TailMoments

/-!
# A uniform polynomial estimate for the two-period denominator

Write t = −log r, m = h + 1/2, z = exp(−mt). The ratio of the exact
denominator to (1+z)⁴ lies between 1 and (41/40)². The degree-six
polynomial below estimates the reciprocal of the latter fourth power.
The error bounds follow from two Bernstein expansions on [0,1].
-/

@[expose] public section
noncomputable section
open Real Dipolar.HermiteWeights Dipolar.TailMoments

namespace Dipolar.Midpoint

def P (z : ℝ) := (997089/1000000) + (-3884356/1000000)*z + (8677648/1000000)*z^2 + (-12806700/1000000)*z^3 +
    (12023861/1000000)*z^4 + (-6404061/1000000)*z^5 + (1459202/1000000)*z^6

variable {z t : ℝ} {h : ℕ}

theorem error (p : 0 ≤ z) (q : z ≤ 1) :
    997/1000 ≤ P z * (1+z)^4 ∧ P z * (1+z)^4 ≤ 1003/1000 := by
  have y := sub_nonneg.mpr q
  have a₁ : 0 ≤ 1000000 * (P z*(1+z)^4 - 997/1000) := by
    have e : 1000000 * (P z*(1+z)^4 - 997/1000) =
      89*(1-z)^18 + 105602*z*(1-z)^17 + 904375*z^2*(1-z)^16 +
      2766864*z^3*(1-z)^15 + 2837594*z^4*(1-z)^14 + 762807*z^5*(1-z)^13 +
      21906009*z^6*(1-z)^12 + 108401188*z^7*(1-z)^11 + 236021337*z^8*(1-z)^10 +
      287397180*z^9*(1-z)^9 + 198986797*z^10*(1-z)^8 + 65334020*z^11*(1-z)^7 +
      1666220*z^12*(1-z)^6 + 2631411*z^13*(1-z)^5 + 9102851*z^14*(1-z)^4 +
      4826464*z^15*(1-z)^3 + 796128*z^16*(1-z)^2 + 1792*z^17*(1-z) +
      5928*z^18 := by unfold P;ring
    rw [e]
    positivity
  have a₂ : 0 ≤ 1000000 * (1003/1000 - P z*(1+z)^4) := by
    have e : 1000000 * (1003/1000 - P z*(1+z)^4) =
      5911*(1-z)^18 + 2398*z*(1-z)^17 + 13625*z^2*(1-z)^16 +
      2129136*z^3*(1-z)^15 + 15522406*z^4*(1-z)^14 + 50645193*z^5*(1-z)^13 +
      89477991*z^6*(1-z)^12 + 82542812*z^7*(1-z)^11 + 26526663*z^8*(1-z)^10 +
      4322820*z^9*(1-z)^9 + 63561203*z^10*(1-z)^8 + 125609980*z^11*(1-z)^7 +
      109717780*z^12*(1-z)^6 + 48776589*z^13*(1-z)^5 + 9257149*z^14*(1-z)^4 +
      69536*z^15*(1-z)^3 + 121872*z^16*(1-z)^2 + 106208*z^17*(1-z) +
      72*z^18 := by unfold P;ring
    rw [e]
    positivity
  constructor <;> linarith only [a₁,a₂]

theorem unit_cube {u : ℝ} (a : 0 ≤ u) : u^2*(1-u) ≤ 4/27 := by
  nlinarith only [mul_nonneg (sq_nonneg (3*u-2)) (show 0 ≤ 3*u+1 by linarith)]

theorem gap (w : 2 ≤ h) (p : 0 ≤ t) :
    (1+exp (-(width h)*t))^4 ≤ scale h (exp (-t)) ∧
      scale h (exp (-t)) ≤ (41/40)^2 * (1+exp (-(width h)*t))^4 := by
  let u := exp (-t/2)
  let r := exp (-t)
  let z := exp (-(width h)*t)
  have a : 0 < u := exp_pos _
  have b : u ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have ra : 0 < r := exp_pos _
  have rb : r ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have za : 0 < z := exp_pos _
  have c : u^2 = r := by
    unfold u r
    rw [← exp_nat_mul]
    push_cast
    ring_nf
  have v : r^h*u = z := by
    unfold u z r width
    rw [← exp_nat_mul,← exp_add]
    congr 1
    ring
  have e : (1+r^h)*(1+r^(h+1)) = (1+z)^2 + r^h*(1-u)^2 := by
    rw [pow_succ,← v]
    linear_combination -(r^h+r^(2*h)) * c
  have d : r^h*(1-u)^2 ≤ 1/40 := by
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ra.le rb w) (sq_nonneg _))
    rw [← c,← mul_pow]
    have j := unit_cube a.le
    have f : 0 ≤ u^2*(1-u) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr b)
    exact (pow_le_pow_left₀ f j 2).trans (by norm_num)
  have g : 0 ≤ r^h*(1-u)^2 := by positivity
  have j : (1+z)^2 ≤ (1+r^h)*(1+r^(h+1)) := by linarith only [e,g]
  have k : (1+r^h)*(1+r^(h+1)) ≤ 41/40 * (1+z)^2 := by nlinarith only [e,d,za,sq_nonneg z]
  have x := pow_le_pow_left₀ (sq_nonneg _) j 2
  have y := pow_le_pow_left₀ (by positivity) k 2
  rw [mul_pow,← pow_mul] at x
  rw [mul_pow,mul_pow,← pow_mul] at y
  exact ⟨x,y⟩

theorem enclosure (w : 2 ≤ h) (p : 0 ≤ t) :
    94/100 * P (exp (-(width h)*t)) ≤ 1 / scale h (exp (-t)) ∧
      1 / scale h (exp (-t)) ≤ 1004/1000 * P (exp (-(width h)*t)) := by
  let z := exp (-(width h)*t)
  have a : 0 < z := exp_pos _
  have m : 0 < width h := by unfold width;positivity
  have b : z ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr m.le) p)
  obtain ⟨d,e⟩ := error a.le b
  have c : 0 ≤ P z := nonneg_of_mul_nonneg_left (by linarith only [d] : 0 ≤ P z * (1+z)^4)
    (by positivity)
  obtain ⟨i,j⟩ := gap w p
  have f : 0 < scale h (exp (-t)) := zero_lt_one.trans_le (scale_ge _ (exp_pos _).le)
  change 94/100 * P z ≤ _ ∧ _ ≤ 1004/1000 * P z
  change (1+z)^4 ≤ _ at i
  change _ ≤ (41/40)^2 * (1+z)^4 at j
  rw [le_div_iff₀ f,div_le_iff₀ f]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left j c,e]
  · linarith only [mul_le_mul_of_nonneg_left i c,d]

end Dipolar.Midpoint
