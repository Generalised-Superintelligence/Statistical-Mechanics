module

public import Thermal.SignalVariance
public import Thermal.ResponseInterval
public import Thermal.CylinderLimit

/-!
# Selection to the left of a checkerboard crossing

A supporting line at an arbitrary translation-invariant law is
compared with one pinned phase at the larger exchange. This works
for an arbitrarily small strict separation of the two exchanges.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset Thermal.Specification Thermal.SquareSignal
open Thermal.Pure Thermal.PeriodicDefects Thermal.TiltedDensity Thermal.StripeSignal
open Thermal.StationaryResponse Thermal.TranslationAverage
open scoped Classical
namespace Thermal.Antialignment

variable {μ ν : Law Plane} {J K β ε : ℝ}

theorem support (b : 0 < β) (s : J < K) (h : At β J μ)
    (f : IsGibbs (dipolar K) β ν) (p : ∀ i, errorAt (stripe 1 true) i ν ≤ ε) :
    response μ + 2 ≤ 8*ε := by
  have u := Periodic.supports (s := 3) (by norm_num) b f p (by norm_num)
    (repeats_stripe (by decide : 0 < 1) true) J
  rw [abs_of_neg (sub_neg.mpr s),StripeSignal.signal_mean (by decide),
    show value 1 true = -2 by norm_num [value,vertical],Periodic.pressure,Periodic.pressure] at u
  apply le_of_mul_le_mul_left _ (sub_pos.mpr s)
  apply le_of_mul_le_mul_left _ b
  linarith only [u,mul_le_mul_of_nonneg_left (ExchangeStrict.tangent b h K) b.le]

def equal (i z : Plane) := {x : State | x i = x (i-z)}

theorem measurable (i z : Plane) : MeasurableSet (equal i z) :=
  (isClosed_eq (continuous_apply i) (continuous_apply (i-z))).measurableSet

def wrong (x : State) (i z : Plane) : ℝ := (Cuts.pair x i (i-z)+1)/2

theorem nonnegative (x : State) (i z : Plane) : 0 ≤ wrong x i z := by
  unfold wrong Cuts.pair Cuts.sign
  split_ifs <;> norm_num

theorem all (x : State) (i : Plane) :
    ∑ z ∈ steps, wrong x i z = signal x i + 2 := by
  simp only [wrong,signal,← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,four]
  push_cast
  ring

theorem local_bound (x : State) (i : Plane) {z : Plane} (v : z ∈ steps) :
    (equal i z).indicator (1 : State → ℝ) x ≤ signal x i + 2 := by
  rw [← all]
  have p : (equal i z).indicator (1 : State → ℝ) x = wrong x i z := by
    by_cases e : x i = x (i-z)
    · rw [Set.indicator_of_mem (show x ∈ equal i z from e),Pi.one_apply,wrong,Cuts.pair,Cuts.sign,
        Cuts.sign,e]
      cases x (i-z) <;> norm_num
    rw [Set.indicator_of_notMem (show x ∉ equal i z from e),wrong,Cuts.pair,Cuts.sign,Cuts.sign]
    cases h₁ : x i <;> cases h₂ : x (i-z) <;> norm_num <;> simp [h₁,h₂] at e
  rw [p]
  exact single_le_sum (fun z _ => nonnegative x i z) v

theorem bond (h : Invariant μ) (i : Plane) {z : Plane} (v : z ∈ steps) :
    (μ : Measure State).real (equal i z) ≤ response μ + 2 := by
  have t := ((TiltedBudget.continuous_signal i).integrable_of_hasCompactSupport
    (μ := (μ : Measure State)) (HasCompactSupport.of_compactSpace _))
  have y := integral_mono ((integrable_const (μ := (μ : Measure State)) (1:ℝ)).indicator
    (measurable i z)) (t.add (integrable_const 2)) (fun x => local_bound x i v)
  change (∫ x, (equal i z).indicator (1 : State → ℝ) x ∂(μ : Measure State)) ≤
    ∫ x, signal x i + 2 ∂(μ : Measure State) at y
  rw [integral_indicator_one (measurable i z),integral_add t (integrable_const _),
    TiltedDensity.signal_mean h,integral_const,probReal_univ,one_smul] at y
  exact y

end Thermal.Antialignment
