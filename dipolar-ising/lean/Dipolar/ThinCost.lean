module

public import Dipolar.WallBox

/-!
# A lower bound for thin rectangles

Along one column the best height for the vertical and corner
terms is two. Evaluate this pair directly and use the same
bound after rotating it.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.PlaneEnergy Dipolar.Stationary
open Dipolar.StrongPlaquette Dipolar.RectangleFlip Dipolar.FiniteChange
open Dipolar.TiedBackground Dipolar.PatternTable Dipolar.WallProfile
open Dipolar.ReversalEnergy Dipolar.OpenHamiltonian Dipolar.Corners
open Dipolar.IntervalPairs (pairs overlap)
open Dipolar.RectangleSplit (side)
open Dipolar.CornerIntegral (corner)
open Dipolar.SpectralGap (sign)
open Real MeasureTheory Set
open Dipolar.CheckerSelection (cost single)
open Dipolar.RectangleGap (span)
namespace Dipolar.ThinCost

theorem side_min {n : ℕ} (p : 0 < n) : side 2 ≤ side n := by
  by_cases h : n = 1
  · subst n
    linarith only [SideGap.short,SideGap.positive]
  exact SideGap.minimum (by omega)

theorem corner_min {m n : ℕ} (a : 0 < m) (b : 0 < n) : corner m 2 ≤ corner m n := by
  rw [CornerIntegral.integral,CornerIntegral.integral]
  refine setIntegral_mono_on (CornerIntegral.finite _ _) (CornerIntegral.finite _ _) measurableSet_Ioi ?_
  intro t h
  have p : 0 < t := h
  have e := exp_pos (-t)
  have l := exp_lt_one_iff.mpr (neg_neg_of_pos p)
  obtain ⟨u,v⟩ := WindowMinimum.minimum e l a
  have w := (WindowMinimum.minimum e l b).2
  rw [CornerIntegral.factorization _ _ p,CornerIntegral.factorization _ _ p]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w (u.trans v)) (density_nn p)

theorem exchange (m n : ℕ) : corner m n = corner n m := by
  rw [CornerIntegral.integral,CornerIntegral.integral]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  rw [CornerIntegral.factorization _ _ ht,CornerIntegral.factorization _ _ ht,mul_comm
    (WindowMinimum.excess _ m)]

theorem one_pair : internal 1 2 = -2*(1-c₁) := by
  unfold internal
  rw [tsum_eq_sum (s := ({0}:Finset ℤ) ×ˢ span) (by
    intro a h
    rw [mem_product,Finset.mem_singleton] at h
    by_cases b : a.1 = 0
    · rw [RectangleGap.outside (show a.2 ∉ span from fun l => h ⟨b,l⟩),mul_zero,mul_zero]
    · have z : IntervalPairs.overlap 1 a.1 = 0 := Nat.sub_eq_zero_of_le (Int.natAbs_pos.mpr b)
      rw [pairs,z,Nat.cast_zero,zero_mul,zero_mul,mul_zero]),sum_product,sum_singleton,
    RectangleGap.expand]
  have a := (BlockEnergy.pair_values (by decide : 0 < 1)).1
  obtain ⟨b,c,d⟩ := BlockEnergy.pair_values (by decide : 0 < 2)
  norm_num [a,b,c,d,OpenHamiltonian.formula,radiusSq,Real.zero_rpow (by norm_num : -(3/2:ℝ) ≠ 0)]
  ring

theorem pair : side 2 + 2*corner 1 2 = 2*single - 4*(1-c₁) - 2*side 1 := by
  have h := RectangleSplit.split 1 2
  rw [amount,one_pair] at h
  push_cast at h
  linarith only [h]

theorem lower {h : ℕ} (p : 0 < h) :
    cost + 46/1000 < side 2 + 2*corner 1 2 - 4*(GibbsStability.exchange true h-c₁) := by
  have b : √2 ≤ 14143/10000 := GaussianMoment.upper (by norm_num) (by norm_num)
  have e : cost = 4*single - 16*(1-c₁) + 2*√2 := rfl
  linarith only [pair,e,b,SideGap.upper,AxisCutoff.cutoff,WallMargin.below p]

theorem one {w h n : ℕ} (a : 2 ≤ w) (b : 2 ≤ h) (p : 0 < n) (k : ℤ) :
    cost + 46/1000 < amount 1 n +
      n * (BlockEnergy.columns w (GibbsStability.exchange true h) k 1 - 1 * side 1) +
      4 * (GibbsStability.exchange true h-c₁) * (1 * (n:ℝ)-1-n) := by
  rw [WallBox.one,RectangleSplit.split]
  push_cast
  linarith only [lower (by omega : 0 < h),side_min p,corner_min (by decide : 0 < 1) p,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (WallOrder.nonnegative a b k)]

theorem horizontal {w h : ℕ} (a : 2 ≤ w) (b : 2 ≤ h) :
    cost + 46/1000 < amount 2 1 +
      (2 * WallSeries.line w - 2 * side 1) - 4 * (GibbsStability.exchange true h-c₁) := by
  rw [RectangleSplit.split,exchange 2 1]
  push_cast
  linarith only [lower (by omega : 0 < h),WallOrder.positive (by omega : 0 < w)]

end Dipolar.ThinCost
