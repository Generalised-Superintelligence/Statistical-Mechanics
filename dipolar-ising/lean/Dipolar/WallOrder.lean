module

public import Dipolar.WallSeries

/-!
# Ordering the boundary fields

The cost at a wall decreases with the width. At an interior
site the positive nearest-neighbour margin dominates the
entire tail of the one-dimensional staggered kernel.
-/

@[expose] public section
noncomputable section
open Real Filter MeasureTheory
open Dipolar.PhysicalMix Dipolar.Periodization Dipolar.KernelBounds
open Dipolar.StrongPlaquette Dipolar.RectangleSplit

open Dipolar.PlaneEnergy Dipolar.PatternTable
open Dipolar.SpectralGap (sign sign_zero sign_one sign_norm sign_neg)
open Dipolar.WallProfile Dipolar.WallSeries
namespace Dipolar.WallOrder

theorem positive {w : ℕ} (p : 0 < w) : 0 < line w := by
  apply mul_pos (by norm_num) (SideGap.strict (finite p) _)
  filter_upwards [valid true] with t v
  obtain ⟨a,b,c⟩ := v
  unfold value
  positivity

theorem decrease {w : ℕ} (p : 0 < w) : line (w+1) < line w := by
  apply mul_lt_mul_of_pos_left _ (by norm_num : (0:ℝ) < 4)
  apply sub_pos.mp
  rw [← integral_sub (finite p) (finite (Nat.succ_pos _))]
  apply SideGap.strict ((finite p).sub (finite (Nat.succ_pos _)))
  filter_upwards [valid true] with t v
  obtain ⟨a,b,c⟩ := v
  apply sub_pos.mpr
  unfold value
  rw [Nat.succ_eq_add_one,Nat.add_sub_cancel,div_lt_div_iff₀ (by positivity) (by positivity)]
  have d := mul_pos (mul_pos a (pow_pos b (w-1))) (sub_pos.mpr c)
  have e : ratio true t ^ w = ratio true t ^ (w-1) * ratio true t := by
    rw [← pow_succ,Nat.sub_add_cancel p]
  rw [pow_succ,e]
  linarith only [d]

theorem two : line 2 = side 1 := by
  rw [line,SideGap.side_eq (by decide : 0 < 1)]
  congr 1
  apply integral_congr_ae
  filter_upwards [valid true] with t v
  rw [(SideGap.shortest v.2.1 v.2.2).1,value]
  norm_num

theorem upper {w : ℕ} (p : 2 ≤ w) : line w ≤ side 1 := by
  induction w, p using Nat.le_induction with
  | base => exact two.le
  | succ w a ih => exact (decrease (by omega : 0 < w)).le.trans ih

theorem decay (n : ℕ) :
    kernel true (↑(n+1:ℕ)+1) ≤ kernel true 2 * (1/20:ℝ)^n := by
  have e := representation true 1
  norm_num at e
  have s := PhysicalMix.term_integrable true 1
  simp only [pow_one] at s
  rw [representation,e,← integral_mul_const]
  apply integral_mono_ae (PhysicalMix.term_integrable true (n+1)) (s.mul_const _)
  filter_upwards [half_gap,valid true] with p h v
  rw [pow_succ',← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v.2.1.le (h.trans StaggerBound.exp_bound) n)
    (mul_pos v.1 v.2.1).le

theorem upper_sum : ∑' n : ℕ, kernel true (n+1) < kernel true 1 + 7/1000 := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/20) (by norm_num)).mul_left
    (kernel true 2)
  have a := (summable_nat_add_iff 1).mpr (kernel_sum true)
  have b := a.tsum_le_tsum decay h.summable
  rw [h.tsum_eq] at b
  rw [(kernel_sum true).tsum_eq_zero_add,Nat.cast_zero,zero_add]
  linarith only [b,StaggerBound.second_sharp]

theorem nonnegative {w h : ℕ} (a : 2 ≤ w) (b : 2 ≤ h) (i : ℤ) :
    0 ≤ field w i (GibbsStability.exchange true h) := by
  have p : 0 < w := by omega
  by_cases e : wall w i
  · rw [endpoint a e]
    exact (positive p).le
  rw [WallSeries.field,interior p e,mul_one]
  have l : total w i ≤ ∑' n : ℕ, kernel true (n+1) := by
    apply (absolute w i).tsum_le_tsum _ (kernel_sum true)
    intro n
    exact mul_le_of_le_one_right (kernel_pos true n).le ((Real.le_norm_self _).trans (WallProfile.bound _ _ _))
  linarith only [l,upper_sum,WallMargin.above b]

end Dipolar.WallOrder
