module

public import Dipolar.StripShape

/-!
# Rational bounds for the first ordinary crossing

The inequality 3r ≤ (1+r)(1+r²) controls the loss in the
zero-mode polynomial. The transverse remainder telescopes.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Finset Dipolar.FirstKernel
open Dipolar.Periodization (kernel)
open Dipolar.PhysicalMix Dipolar.EdgeConstants Dipolar.ZeroMode
open Dipolar.FirstBand (s)
open Dipolar.LimitEnergy (spinCost)
namespace Dipolar.StripConstants

theorem lower : 186/100 < spinCost := by
  unfold spinCost LimitEnergy.total
  linarith only [NeelThresholds.estimate,StaggeredSelection.vertical,
    WallOrder.upper_sum,ShortSums.first]

theorem tail (n : ℕ) :
    term false (n+11) ≤ 1/(2*((n:ℝ)+10)^2) - 1/(2*((↑(n+1:ℕ):ℝ)+10)^2) := by
  have l : ((n:ℝ)+11)^3 ≤ √((1+((n:ℝ)+11)^2)^3) := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (by linarith) 3
  rw [term_eq,ExactPowers.radical]
  simp only [FirstKernel.sign,Bool.false_eq_true,ite_false,one_pow,one_mul]
  push_cast
  refine (one_div_le_one_div_of_le (by positivity) l).trans ?_
  rw [show (n:ℝ)+1+10 = n+11 by ring]
  field_simp
  linarith only [show (0:ℝ) ≤ n by positivity]

def series : List ExactPowers.Term :=
  [(1,-1),(2,-2),(5,-2),(10,-2),(17,-2),(26,-2),(37,-2),(50,-2),(65,-2),(82,-2),(101,-2)]

set_option maxHeartbeats 1000000 in
theorem kernel_upper : kernel false 1 < 203/100 := by
  obtain ⟨w,r⟩ := transverse false
  have h : Summable (fun i => term false (i+11)) := (summable_nat_add_iff 11).mpr w
  have v : ∑' i, term false (i+11) ≤ 1/200 := by
    apply h.tsum_le_of_sum_range_le
    intro n
    refine (sum_le_sum (fun i _ => tail i)).trans ?_
    rw [sum_range_sub' (fun i : ℕ => 1/(2*((i:ℝ)+10)^2))]
    norm_num
    positivity
  have a : -2020000000 < ExactPowers.certificate series := by decide +kernel
  have b := ExactPowers.bound series
  have c : (-2020000000:ℝ) < ExactPowers.certificate series := by exact_mod_cast a
  norm_num [ExactPowers.scale] at b
  have t : ExactPowers.value series = term false 0 - 2 * ∑ n ∈ Finset.range 11, term false n := by
    norm_num [ExactPowers.value,series,term_eq,FirstKernel.sign,Finset.sum_range_succ]
    ring
  rw [r,← w.sum_add_tsum_nat_add 11]
  linarith only [b,c,t,v]

def gap (r : ℝ) := 1 - edgeSlope r / 2

theorem envelope (r : ℝ) (p : 0 < r) (v : r < 1) :
    2*r - r^2 - 1/3 * r^3 + 1/3 * r^4 ≤ gap r := by
  have h : 3*r ≤ (1+r)*(1+r^2) := by linarith only [sq_nonneg (1-r),pow_pos p 3]
  rw [gap,edgeSlope]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (pow_nonneg p.le 3) (sub_nonneg.mpr v.le))]

theorem exchange : s 1 < 127/100 := by
  have e : EdgeMean.weighted gap = fun p => amplitude false p - EdgeMean.weighted edgeSlope p / 2 := by
    ext p
    unfold EdgeMean.weighted gap
    ring
  have t : Integrable (EdgeMean.weighted gap) (law false) := by
    rw [e]; exact EdgeMean.mass.1.sub (EdgeMean.slope_int.div_const 2)
  have q := ((((power 1).smul 2).add ((power 2).smul (-1))).add
    ((power 3).smul (-(1/3)))).add ((power 4).smul (1/3))
  simp only [pow_one,one_mul,neg_mul,← sub_eq_add_neg] at q
  have z := EdgeMean.lower t q envelope (b := 0) (by
    intro r a b
    unfold gap edgeSlope
    field_simp
    linarith only [a,sq_nonneg r,pow_pos a 3])
  rw [EdgeMean.mean,e,integral_sub EdgeMean.mass.1 (EdgeMean.slope_int.div_const 2),
    integral_div,EdgeMean.mass.2] at z
  rw [FirstBand.first,EdgeInterpolation.m,EdgeMean.mean]
  norm_num at z
  linarith only [z,kernel_upper]

end Dipolar.StripConstants
