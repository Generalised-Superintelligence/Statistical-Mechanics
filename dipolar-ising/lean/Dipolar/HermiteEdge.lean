module

public import Dipolar.HermiteWeights

/-!
# Exact contact of the interpolant with every stripe frequency

The symbol of one geometric ratio splits into a constant, a cosine
polynomial and a nonnegative remainder. Its two node factors are
the exact antiperiodicity conditions at the two competing widths.
-/

@[expose] public section
noncomputable section
open Real Finset
open Dipolar.EdgeSeries Dipolar.HermiteWeights Dipolar.SineBlock

namespace Dipolar.HermiteEdge

def nodes (h : ℕ) (x : ℝ) := (1+cosine x h)*(1+cosine x (h+1))
def rest (h : ℕ) (x r : ℝ) :=
  2 * (r^h)^2 * (1-r^2) * nodes h x / (scale h r * (1-2*r*cos x+r^2))
def offset (h : ℕ) (r : ℝ) :=
  let a := r^h
  let b := r^(h+1)
  (-(b^2 + 2*a*b + a^2*b^2 + 2*a^2*b + 2*a*b^2)/(r * scale h r))

variable {r : ℝ} {h : ℕ}

theorem expand (h : ℕ) (x : ℝ) :
    2 * nodes h x = 2 + cos x + 2*cosine x h + 2*cosine x (h+1) + cosine x (2*h+1) := by
  have a : ((2*h+1:ℕ):ℝ)*x = ((h+1:ℕ):ℝ)*x + h*x := by push_cast;ring
  have b : cos x = cos (((h+1:ℕ):ℝ)*x - h*x) := by congr 1;push_cast;ring
  simp only [nodes,cosine,a]
  rw [b,cos_add,cos_sub]
  ring

theorem nonnegative (h : ℕ) (x : ℝ) : 0 ≤ nodes h x :=
  mul_nonneg (by unfold cosine; linarith only [neg_one_le_cos (h*x)])
    (by unfold cosine; linarith only [neg_one_le_cos ((h+1:ℕ)*x)])

theorem lower (h : ℕ) (x : ℝ) (p : 0 < r) (u : r < 1) :
    0 ≤ rest h x r := by
  have c := sub_pos.mpr (show r^2 < 1 by nlinarith)
  have a := nonnegative h x
  have b : 0 < scale h r := lt_of_lt_of_le zero_lt_one (scale_ge h p.le)
  have d := denominator p u (cos_le_one x)
  unfold rest
  positivity

set_option maxHeartbeats 800000 in
theorem interpolate (w : 1 ≤ h) (x : ℝ) (p : 0 < r) (u : r < 1) :
    line r (cos x) =
      offset h r + (∑ n ∈ all h, raw h n r * cosine x n) + rest h x r := by
  have z : 0 < scale h r := lt_of_lt_of_le zero_lt_one (scale_ge h p.le)
  have d := denominator p u (cos_le_one x)
  have b := symbol r x (by omega : 1 ≤ 2*h+1)
  have c := symbol r x (by omega : 1 ≤ h+1)
  have a := symbol r x w
  rw [combine_all,offset,line,rest]
  have m := expand h x
  generalize hd : 1-2*r*cos x+r^2 = D at b c a d ⊢
  field_simp
  have t : r^(2*h+1) = r^h*(r^h*r) := by rw [pow_succ,mul_comm 2 h,pow_mul];ring
  simp only [← hd,scale,t,pow_succ r h] at a b c ⊢
  linear_combination -b - 2*r^h*c - 2*(r^h*r)*a - r*(r^h)^2*(1-r^2)*m

end Dipolar.HermiteEdge
