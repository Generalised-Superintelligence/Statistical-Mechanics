module

public import Dipolar.HeatScheme

/-!
# Two small integer sums for the first eleven rows and columns
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel
open Dipolar.HeatBalance (time)
open Dipolar.HeatCoefficients (square weight discount)
open Dipolar.TailMoments (width)
open Dipolar.WidePowers (dim)
open scoped Classical
open Dipolar.HeatScheme (gain cost)
open Dipolar.ExactPowers (scale power down)
namespace Dipolar.HeatBase

def debit (h : ℕ) := (1510 * scale) / (2*h+1)^3 + 1
def price (h i j : ℕ) := 4 * i * j * (2 * down (i^2+j^2) - debit h)
def bill (h : ℕ) :=
  ∑ j ∈ range 11, ∑ i ∈ range 11, price h (i+1) (j+1)

variable {h k i j : ℕ}

theorem discount_eq (h : ℕ) : discount (time 5 h) = 1510 / (2*(h:ℝ)+1)^3 := by
  rw [discount,time,Real.sqrt_sq (div_pos (by norm_num) (dim h)).le,width]
  field_simp
  ring

theorem rate (e : k ≤ h) : (scale:ℝ) * discount (time 5 h) ≤ debit k := by
  have z : 1510 * scale < debit k * (2*k+1)^3 := by
    rw [debit]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  rw [discount_eq,← mul_div_assoc]
  have p : (0:ℝ) < 2*k+1 := by positivity
  refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ p.le (by exact_mod_cast (by omega : 2*k+1 ≤ 2*h+1)) 3))
    ((div_le_iff₀ (by positivity)).mpr ?_)
  rw [mul_comm (scale:ℝ)]
  exact_mod_cast z.le

theorem point (e : k ≤ h) (i j : ℕ) :
    (price k i j:ℝ) ≤ scale * cost (time 5 h) i j := by
  have r : power (i^2+j^2) = interaction (i,j) := by
    simp [power,interaction,radiusSq]
  have z := (ExactPowers.enclosure (i^2+j^2)).1
  rw [r] at z
  have t : (↑(2 * down (i^2+j^2) - debit k : ℕ):ℝ) ≤
      scale * weight (time 5 h) i j := by
    rcases le_total (debit k) (2 * down (i^2+j^2)) with d|d
    · rw [Nat.cast_sub d,Nat.cast_mul,Nat.cast_ofNat]
      have b := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ)
        (2 * interaction (i,j) - discount (time 5 h))) (Nat.cast_nonneg (α:=ℝ) scale)
      rw [weight]
      linarith only [b,rate e,z]
    rw [Nat.sub_eq_zero_of_le d,Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (HeatCoefficients.nn ..)
  rw [price,cost,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left t (by positivity : (0:ℝ) ≤ 4 * i * j)]

theorem estimate (e : k ≤ h) : (bill k:ℝ) ≤ scale * gain (time 5 h) 11 := by
  simp only [bill,gain,Nat.cast_sum,mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => point e _ _

set_option maxHeartbeats 2000000 in
theorem first (e : 60 ≤ h) : 345/10 ≤ gain (time 5 h) 11 := by
  have z : 34500000000 ≤ bill 60 := by decide +kernel
  have k : (34500000000:ℝ) ≤ bill 60 := by exact_mod_cast z
  have d := k.trans (estimate e)
  norm_num [scale] at d
  linarith only [d]

set_option maxHeartbeats 2000000 in
theorem second (e : 68 ≤ h) : 38 ≤ gain (time 5 h) 11 := by
  have z : 38000000000 ≤ bill 68 := by decide +kernel
  have k : (38000000000:ℝ) ≤ bill 68 := by exact_mod_cast z
  have d := k.trans (estimate e)
  norm_num [scale] at d
  linarith only [d]

end Dipolar.HeatBase
