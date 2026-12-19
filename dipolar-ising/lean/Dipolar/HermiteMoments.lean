module

public import Dipolar.HermiteEdge
public import Dipolar.FirstBand

/-!
# The constant and linear terms at the crossing

The first moment of the short coefficients minus the first moment
of the long ones is the exchange at the crossing. The mass of the
long coefficients fixes the constant, after adding the remainder
at zero. Both computations hold before taking the physical mixture.
-/

@[expose] public section
noncomputable section
open Finset Real
open Dipolar.EdgeSeries Dipolar.HermiteWeights Dipolar.HermiteEdge Dipolar.SineBlock

namespace Dipolar.HermiteMoments

def wall (h : ℕ) (r : ℝ) := WidthKernel.profile r h / (1-r)^2
def weight (h : ℕ) (r : ℝ) := (1-r)^2 * (r * scale h r)

variable {r : ℝ} {h : ℕ}

theorem weight_pos (h : ℕ) (p : 0 < r) (u : r < 1) : 0 < weight h r := by
  have k := sub_pos.mpr u
  unfold weight scale
  positivity

theorem widths (h : ℕ) (p : 0 < r) (u : r < 1) :
    weight h r * wall h r = r*(1-(r^h)^2)*(1+r^(h+1))^2 ∧
    weight h r * wall (h+1) r = r*(1-(r^(h+1))^2)*(1+r^h)^2 := by
  have d := sub_pos.mpr u
  unfold weight scale wall WidthKernel.profile
  constructor <;> field_simp <;> ring

theorem remainder (h : ℕ) (p : 0 < r) (u : r < 1) :
    weight h r * rest h 0 r = 8*r*(r^h)^2*(1-r^2) := by
  have d := sub_pos.mpr u
  have z : 0 < scale h r := lt_of_lt_of_le zero_lt_one (scale_ge h p.le)
  simp only [rest,nodes,cosine,mul_zero,cos_zero,mul_one,
    show 1-2*r+r^2 = (1-r)^2 by ring,weight]
  field_simp
  ring

theorem factor (h : ℕ) (p : 0 < r) (x : ℝ) :
    weight h r * (x/(r * scale h r)) = (1-r)^2 * x := by
  have z : 0 < scale h r := lt_of_lt_of_le zero_lt_one (scale_ge h p.le)
  rw [weight,mul_assoc,mul_div_cancel₀ _ (by positivity)]

theorem total (h : ℕ) (p : 0 < r) (u : r < 1) :
    4 * (∑ n ∈ long h, raw h n r) + rest h 0 r =
      2 * (wall (h+1) r - wall h r) := by
  have m := high (fun _ => 1) h r
  simp only [mul_one] at m
  apply mul_left_cancel₀ (weight_pos h p u).ne'
  rw [mul_add,mul_left_comm _ 4,m,factor h p,remainder h p u,
    mul_left_comm _ 2,mul_sub (weight h r),(widths h p u).1,(widths h p u).2,
    mul_left_comm _ (r^h),mass r (by omega : 1 ≤ h+1),pow_succ r h]
  ring

theorem translated (h : ℕ) (r : ℝ) :
    test r (h+1) (fun n => ((h+n:ℕ):ℝ)) =
      h * test r (h+1) (fun _ => 1) + test r (h+1) Nat.cast := by
  simp only [test,Nat.cast_add,mul_add,mul_one,sum_add_distrib,mul_sum,mul_comm _ (h:ℝ)]

set_option maxHeartbeats 600000 in
theorem first (w : 1 ≤ h) (p : 0 < r) (u : r < 1) :
    (∑ n ∈ all h, raw h n r * n) - 2 * (∑ n ∈ long h, raw h n r * n) =
      (h+1) * wall h r - h * wall (h+1) r := by
  apply mul_left_cancel₀ (weight_pos h p u).ne'
  rw [mul_sub,mul_left_comm (weight h r) 2,combine_all Nat.cast,high Nat.cast,
    translated,factor h p,factor h p,mul_sub (weight h r),
    mul_left_comm (weight h r) (h+1:ℝ),mul_left_comm (weight h r) (h:ℝ),
    (widths h p u).1,(widths h p u).2]
  have a := moment r (show 1 ≤ 2*h+1 by omega)
  have b := moment r w
  have c := mass r (show 1 ≤ h+1 by omega)
  have t : r^(2*h+1) = r^h*(r^h*r) := by rw [pow_succ,mul_comm 2 h,pow_mul];ring
  simp only [t,pow_succ r h,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at a b c ⊢
  linear_combination a + 2*r^h*r*b - 2*r^h*h*c

end Dipolar.HermiteMoments
