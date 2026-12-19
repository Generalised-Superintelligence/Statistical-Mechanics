module

public import Dipolar.Frequency

/-!
# Replacing the cosine radius by a Euclidean radius

On the bounded window both radii are at most one before rescaling.
The difference between their squares has a factor x²y². A bound
only in terms of x²+y² would give no control near the axes.
-/

@[expose] public section
noncomputable section
open Real Set Dipolar.Frequency
open Dipolar.SecondPolynomial (X)

namespace Dipolar.FrequencyScale

variable {x y u v m : ℝ}

theorem monotone : MonotoneOn (fun x => X x - 5/12*x^2) (Icc (0:ℝ) 1) := by
  have d (x : ℝ) : HasDerivAt (fun t => X t - 5/12*t^2) (sin x - 5/6*x) x := by
    have e : HasDerivAt X (sin x) x := by
      simpa only [X,neg_neg] using! (hasDerivAt_cos x).const_sub 1
    have j : HasDerivAt (fun t : ℝ => 5/12*t^2) (5/6*x) x := by
      convert ((hasDerivAt_id' x).fun_pow 2).const_mul (5/12) using 1
      norm_num only [Nat.cast_ofNat];ring
    exact e.sub j
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun t _ => (d t).continuousAt.continuousWithinAt)
    (fun t _ => (d t).hasDerivWithinAt) ?_
  intro t h
  obtain ⟨l,r⟩ := show t ∈ Icc (0:ℝ) 1 from interior_subset h
  have b : t^3 ≤ t^1 := pow_le_pow_of_le_one l r (by decide)
  rw [pow_one] at b
  linarith only [b,NodeLocation.sine l]

theorem inverse (i : u ∈ Icc (0:ℝ) 1) (j : v ∈ Icc (0:ℝ) 1) :
    5/12*|u^2-v^2| ≤ |X u-X v| := by
  rcases le_total u v with e|e
  · rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ i.1 e 2))]
    linarith only [neg_le_abs (X u-X v),monotone i j e]
  · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ j.1 e 2))]
    linarith only [le_abs_self (X u-X v),monotone j i e]

theorem bounds (p : x^2+y^2 ≤ 1/10) :
    z x y ∈ Icc (0:ℝ) 1 ∧ NodeWindow.radial x y ∈ Icc (0:ℝ) 1 ∧ X (NodeWindow.radial x y) = X x+X y := by
  have a : 0 ≤ z x y := sqrt_nonneg _
  have b : z x y ≤ 1 := by nlinarith only [radius x y,p]
  have g : X x+X y ≤ 1/20 := by
    unfold X
    linarith only [one_sub_sq_div_two_le_cos (x:=x),one_sub_sq_div_two_le_cos (x:=y),p]
  have j : X (NodeWindow.radial x y) = X x+X y := CornerChart.axis
    (add_nonneg (SecondPolynomial.range x).1 (SecondPolynomial.range y).1) (by linarith)
  refine ⟨⟨a,b⟩,⟨arccos_nonneg _,?_⟩,j⟩
  by_contra! t
  have k := NodeComparison.increasing (by norm_num) t.le (arccos_le_pi _)
  linarith only [k,NodeLocation.cosine (by norm_num : (0:ℝ) ≤ 1),g,j]

theorem mismatch (p : x^2+y^2 ≤ 1/10) :
    |NodeWindow.radial x y ^ 2 - z x y ^ 2| ≤ area x y / 5 := by
  obtain ⟨i,j,e⟩ := bounds p
  have h := inverse j i
  rw [e] at h
  have b := cancellation x y (show (0:ℝ) ≤ 1 by norm_num)
  simp only [gap,Frequency.drop,mul_one,one_pow] at b
  unfold X at h
  linarith only [h,b]

theorem scale (a : 0 ≤ m) (x y : ℝ) : z (m*x) (m*y) = m*z x y := by
  have b := sqrt_nonneg (x^2+y^2)
  have c : 0 ≤ m*z x y := mul_nonneg a b
  rw [← sqrt_sq c,mul_pow,radius,mul_add,← mul_pow,← mul_pow]
  rfl

theorem rescaled (a : 32 ≤ m) (p : (m*x)^2+(m*y)^2 ≤ 100) : x^2+y^2 ≤ 1/10 := by
  have q : (1024:ℝ) ≤ m^2 := by nlinarith
  linarith only [p,mul_le_mul_of_nonneg_right q (add_nonneg (sq_nonneg x) (sq_nonneg y))]

theorem drift (a : 32 ≤ m) (p : (m*x)^2+(m*y)^2 ≤ 100) (n : ℕ) :
    |StripeContact.drop n (NodeWindow.radial x y) - drop (z (m*x) (m*y)) (n/m)| ≤
      (n/m)^2 / 10240 * area (m*x) (m*y) := by
  have r : 0 < m := by linarith
  have q : (1024:ℝ) ≤ m^2 := by nlinarith
  have e := mismatch (rescaled a p)
  rw [scale r.le,StripeContact.drop,EdgeSeries.cosine,drop,
    show m*z x y*(n/m)=n*z x y by field_simp]
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  apply le_trans (Frequency.lipschitz _ _)
  rw [mul_pow,mul_pow,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left e (sq_nonneg _)) (by norm_num))
  rw [area,area]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right q
    (show 0 ≤ (n:ℝ)^2*(x^2*y^2) by positivity),q]

end Dipolar.FrequencyScale
