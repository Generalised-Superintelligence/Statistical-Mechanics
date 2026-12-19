module

public import Dipolar.AngularMoments

/-!
# Short transverse sums for the first ordinary crossing

We bound two staggered coefficients from above by pairing the
remaining terms, and an ordinary coefficient from below by
discarding a positive tail.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory
open Dipolar.PhysicalMix Dipolar.Periodization Dipolar.Wave Dipolar.KernelBounds
open Dipolar.Moments Dipolar.WidthKernel
namespace Dipolar.ShortSums

def firstList : List ExactPowers.Term :=
  [(1,-1), (2,2), (5,-2), (10,2), (17,-2), (26,2), (37,-2), (50,2), (65,-2), (82,2),
   (101,-2), (122,2), (145,-2), (170,2), (197,-2)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem first : kernel true 1 < 428/1000 := by
  have a : -428000000 < ExactPowers.certificate firstList := by decide +kernel
  have b := ExactPowers.bound firstList
  have c : (-428000000:ℝ) < ExactPowers.certificate firstList := by exact_mod_cast a
  norm_num [ExactPowers.scale] at b
  have h := WallConstants.transverse (by norm_num : (1:ℝ) ≤ 1)
  have e : ExactPowers.value firstList =
      WallConstants.term 1 0 - 2 * ∑ n ∈ Finset.range 15, WallConstants.term 1 n := by
    rw [show (1:ℝ) = ↑(1:ℕ) by norm_num]
    simp only [WallConstants.power,Finset.sum_range_succ]
    norm_num [ExactPowers.value,firstList]
    ring
  have u := WallConstants.paired (by norm_num : (1:ℝ) ≤ 1) 15
  norm_num at u
  rw [h.2,← h.1.sum_add_tsum_nat_add 15]
  linarith only [e,b,c,u]

def secondList : List ExactPowers.Term :=
  [(4,-1), (5,2), (8,-2), (13,2), (20,-2), (29,2), (40,-2), (53,2), (68,-2), (85,2),
   (104,-2), (125,2), (148,-2), (173,2), (200,-2), (229,2), (260,-2), (293,2), (328,-2)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem second : kernel true 2 < 636/100000 := by
  have a : -6360000 < ExactPowers.certificate secondList := by decide +kernel
  have b := ExactPowers.bound secondList
  have c : (-6360000:ℝ) < ExactPowers.certificate secondList := by exact_mod_cast a
  norm_num [ExactPowers.scale] at b
  have h := WallConstants.transverse (by norm_num : (1:ℝ) ≤ 2)
  have e : ExactPowers.value secondList =
      WallConstants.term 2 0 - 2 * ∑ n ∈ Finset.range 19, WallConstants.term 2 n := by
    rw [show (2:ℝ) = ↑(2:ℕ) by norm_num]
    simp only [WallConstants.power,Finset.sum_range_succ]
    norm_num [ExactPowers.value,secondList]
    ring
  have u := WallConstants.paired (by norm_num : (1:ℝ) ≤ 2) 19
  norm_num at u
  rw [h.2,← h.1.sum_add_tsum_nat_add 19]
  linarith only [e,b,c,u]

def ordinaryList : List ExactPowers.Term :=
  [(1,1), (2,2), (5,2), (10,2), (17,2), (26,2), (37,2), (50,2), (65,2), (82,2), (101,2),
   (122,2), (145,2), (170,2), (197,2), (226,2), (257,2), (290,2), (325,2), (362,2), (401,2),
   (442,2), (485,2), (530,2), (577,2), (626,2), (677,2), (730,2), (785,2), (842,2), (901,2),
   (962,2), (1025,2), (1090,2), (1157,2), (1226,2)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem ordinary : 2024/1000 < kernel false 1 := by
  have a : 2024000000 < ExactPowers.certificate ordinaryList := by decide +kernel
  have b := ExactPowers.bound ordinaryList
  have c : (2024000000:ℝ) < ExactPowers.certificate ordinaryList := by exact_mod_cast a
  norm_num [ExactPowers.scale] at b
  have e : ExactPowers.value ordinaryList =
      2 * ∑ n ∈ Finset.range 36, FirstKernel.term false n - FirstKernel.term false 0 := by
    norm_num [ExactPowers.value,ordinaryList,FirstKernel.term_eq,FirstKernel.sign,Finset.sum_range_succ]
    ring
  have u : 0 ≤ ∑' n : ℕ, FirstKernel.term false (n+36) := by
    refine tsum_nonneg fun n => ?_
    simp [FirstKernel.term,FirstKernel.sign,coefficient]
    positivity
  rw [(FirstKernel.transverse false).2,← (FirstKernel.transverse false).1.sum_add_tsum_nat_add 36]
  linarith only [e,b,c,u]

end Dipolar.ShortSums
