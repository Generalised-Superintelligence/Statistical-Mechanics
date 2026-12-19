module

public import Dipolar.RatioCheck
public import Dipolar.Midpoint

/-!
# Uniform denominator bounds at wide crossings

The degree ten polynomial is scaled by a billion. Both bounds include
the difference between two adjacent integer widths and their midpoint.
-/

@[expose] public section
noncomputable section
open Real Dipolar.HermiteWeights Dipolar.TailMoments Dipolar.RatioCheck

namespace Dipolar.WideScale

def coeff : List ℤ :=
  [999993342, -3999245929, 9977515534, -19699949001, 32762062317, -45474803711,
   50236776504, -41355055961, 23358324189, -7974183961, 1231067093]
def P := Reciprocal.eval coeff
def low : ℕ := 999990000
def high : ℕ := 1000670000

variable {z t : ℝ} {h : ℕ}

theorem error (a : 0 ≤ z) (b : z < 1) :
    (low:ℝ) ≤ P z * (1+z)^4 ∧ P z * (1+z)^4 ≤ 1000010000 := by
  have g : 0 ≤ z/(1-z) := div_nonneg a (sub_nonneg.mpr b.le)
  have j := variable_at a b
  have o : Holds (z/(1-z)) 1 1 := by simpa using! nat (z/(1-z)) 1
  have e := (j.eval coeff).mul ((o.add j).pow 4)
  constructor
  · exact (nat _ low).le e g (n:=40) (by decide +kernel)
  · simpa only [Nat.cast_ofNat,P] using e.le (nat _ 1000010000) g (n:=40) (by decide +kernel)

theorem offset (a : 0 < z) (b : z < 1) : z^40*(1-z)^2 ≤ 1/3060 := by
  have e := one_add_mul_le_pow (show -2 ≤ 20/21/z-1 by
    linarith only [show 0 ≤ 20/21/z by positivity]) 21
  norm_num only [Nat.cast_ofNat] at e
  have k : z^20*(1-z) ≤ (20/21:ℝ)^21/20 := by
    rw [show 1+(20/21/z-1)=20/21/z by ring,div_pow,le_div_iff₀ (by positivity)] at e
    field_simp at e
    linarith only [e]
  rw [show 40=20*2 by rfl,pow_mul,← mul_pow]
  exact (pow_le_pow_left₀ (mul_nonneg (by positivity) (sub_nonneg.mpr b.le)) k 2).trans
    (by norm_num)

theorem gap (w : 20 ≤ h) (p : 0 < t) :
    (1+exp (-(width h)*t))^4 ≤ scale h (exp (-t)) ∧
      scale h (exp (-t)) ≤ (3061/3060)^2 * (1+exp (-(width h)*t))^4 := by
  let u := exp (-t/2)
  let r := exp (-t)
  let z := exp (-(width h)*t)
  have a : 0 < u := exp_pos _
  have b : u < 1 := exp_lt_one_iff.mpr (by linarith)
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
  have d : r^h*(1-u)^2 ≤ 1/3060 := by
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ra.le rb w) (sq_nonneg _))
    rw [← c,← pow_mul]
    exact offset a b
  have g : 0 ≤ r^h*(1-u)^2 := by positivity
  have j : (1+z)^2 ≤ (1+r^h)*(1+r^(h+1)) := by linarith only [e,g]
  have k : (1+r^h)*(1+r^(h+1)) ≤ 3061/3060 * (1+z)^2 := by nlinarith only [e,d,za,sq_nonneg z]
  have x := pow_le_pow_left₀ (sq_nonneg _) j 2
  have y := pow_le_pow_left₀ (by positivity) k 2
  rw [mul_pow,← pow_mul] at x
  rw [mul_pow,mul_pow,← pow_mul] at y
  exact ⟨x,y⟩

theorem enclosure (w : 20 ≤ h) (p : 0 < t) :
    (low:ℝ) ≤ P (exp (-(width h)*t)) * scale h (exp (-t)) ∧
    P (exp (-(width h)*t)) * scale h (exp (-t)) ≤ (high:ℝ) := by
  let z := exp (-(width h)*t)
  have y : 0 < width h := by unfold width;positivity
  have a : 0 < z := exp_pos _
  have b : z < 1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) p)
  obtain ⟨l,r⟩ := error a.le b
  have c : 0 ≤ P z := nonneg_of_mul_nonneg_left (le_trans (by positivity) l) (by positivity)
  obtain ⟨i,j⟩ := gap w p
  refine ⟨l.trans (mul_le_mul_of_nonneg_left i c),
    (mul_le_mul_of_nonneg_left j c).trans ?_⟩
  change P z * ((3061/3060)^2*(1+z)^4) ≤ _
  norm_num only [high,Nat.cast_ofNat]
  linarith only [r]

end Dipolar.WideScale
