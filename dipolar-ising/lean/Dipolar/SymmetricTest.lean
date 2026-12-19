module

public import Dipolar.DiagonalPrice

/-!
# Counting a diagonal plaquette only once

The four directed corners have the same mean exchange slope.
Averaging their slopes before charging imbalanced squares removes
the extra diagonal term. This improvement matters at the first
checkerboard crossing.
-/

@[expose] public section
noncomputable section
open MeasureTheory Dipolar.Stationary Dipolar.SpectralLaw
open Dipolar.PatternTable Dipolar.DiagonalTest Dipolar.DiagonalPrice
open Dipolar.Corners (east north total penalty)
open Dipolar.Moments (threshold)
open Dipolar.PlaneKernel (Site)
open Dipolar.SpectralGap (cost)

namespace Dipolar.SymmetricTest

def average (x : Config) :=
  -(spin 0 x * spin east x + spin 0 x * spin north x +
    spin north x * spin (east+north) x + spin east x * spin (east+north) x) / 4

def fee (i j : ℕ) (x : Config) :=
  penalty (shift (pt i j) x) + if i = j then average (shift (pt i j) x) else 0

def invoice (n : ℕ) (x : Config) :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, fee i j x

variable {n : ℕ} {μ : Measure Config} [IsProbabilityMeasure μ]

theorem corners (x : Config) : 0 ≤ penalty x + average x ∧
    (total x ≠ 0 → 1 ≤ penalty x + average x) ∧
    (1 ≤ toll x → 1 ≤ penalty x + average x) := by
  unfold toll Accumulation.slope average penalty total spin
  cases x 0 <;> cases x east <;> cases x north <;> cases x (east+north) <;> norm_num

theorem nonneg (i j : ℕ) (x : Config) : 0 ≤ fee i j x := by
  unfold fee
  split
  · exact (corners _).1
  · rw [add_zero,penalty]
    positivity

theorem individual (p : 0 < n) (x : Config) :
    (misses n).indicator (fun _ => (1:ℝ)) x ≤ invoice n x := by
  have u (i : ℕ) (_ : i ∈ Finset.range n) :=
    Finset.sum_nonneg (s:=Finset.range n) (fun j _ => nonneg i j x)
  by_cases e : x ∈ misses n
  · rw [Set.indicator_of_mem e]
    by_contra! v
    have a (i : ℕ) (r : i < n) (j : ℕ) (s : j < n) : fee i j x < 1 := by
      apply lt_of_le_of_lt _ v
      exact (Finset.single_le_sum (fun k _ => nonneg i k x) (Finset.mem_range.mpr s)).trans
        (Finset.single_le_sum u (Finset.mem_range.mpr r))
    refine match_square p ?_ ?_ e
    · intro i r j s
      by_contra d
      apply (a i r j s).not_ge
      unfold fee
      split
      · exact (corners _).2.1 d
      · rw [add_zero]; exact (price _).2.1 d
    · intro i r
      have t := a i r i r
      rw [fee,ite_eq_left rfl] at t
      exact lt_of_not_ge fun z => t.not_ge ((corners _).2.2 z)
  · rw [Set.indicator_of_notMem e]
    exact Finset.sum_nonneg u

@[fun_prop] theorem cont : Continuous average := by unfold average; fun_prop
@[fun_prop] theorem continuous_fee (i j : ℕ) : Continuous (fee i j) := by
  unfold fee
  by_cases h : i = j <;> simp only [h,↓reduceIte] <;> fun_prop

theorem mean (inv : Invariant μ) : (∫ x, average x ∂μ) = rate μ := by
  unfold average rate
  rw [integral_div,integral_neg,Corners.add,Corners.add,Corners.add,
    centered inv,centered inv,centered inv,centered inv,
    sub_zero,sub_zero,add_sub_cancel_right,add_sub_cancel_left] <;> try fun_prop
  ring

theorem fee_mean (inv : Invariant μ) (i j : ℕ) :
    (∫ x, fee i j x ∂μ) = cost (pair μ) + if i = j then rate μ else 0 := by
  unfold fee
  by_cases h : i = j
  · simp only [h,ite_true]
    rw [Corners.add,(inv _).integral_comp' penalty,(inv _).integral_comp' average,
      Corners.mean inv,mean inv] <;> fun_prop
  simp only [ite_eq_right h,add_zero]
  exact ((inv _).integral_comp' penalty).trans (Corners.mean inv)

theorem upper (inv : Invariant μ) (p : 0 < n) :
    μ.real (misses n) ≤ n * rate μ + (n:ℝ)^2 * cost (pair μ) := by
  have e : MeasurableSet (misses n) := (BlockTest.closed _ _).measurableSet
  have v := integral_mono ((integrable_const 1).indicator e)
    (Corners.integrable (μ:=μ) (f:=invoice n) (by unfold invoice; fun_prop)) (individual p)
  have a (i : ℕ) (u : i ∈ Finset.range n) :
      (∫ x, ∑ j ∈ Finset.range n, fee i j x ∂μ) = n * cost (pair μ) + rate μ := by
    rw [integral_finsetSum _ (fun _ _ => Corners.integrable (by fun_prop))]
    simp [fee_mean inv,Finset.sum_add_distrib,u]
  unfold invoice at v
  rw [integral_indicator_const _ e,smul_eq_mul,mul_one,
    integral_finsetSum _ (fun _ _ => Corners.integrable (by fun_prop))] at v
  refine v.trans_eq ?_
  rw [Finset.sum_congr rfl a,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

end Dipolar.SymmetricTest
