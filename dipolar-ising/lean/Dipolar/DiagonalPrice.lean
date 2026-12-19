module

public import Dipolar.DiagonalTest

/-!
# Stationary cost of the diagonal test

The expectation of the local exchange slope gives the exact change in
energy at fixed spin law. This normalization counts each bond once.
-/

@[expose] public section
noncomputable section
open MeasureTheory Dipolar.Stationary Dipolar.BlockTest Dipolar.SpectralLaw
open Dipolar.PatternTable Dipolar.DiagonalTest
open Dipolar.Corners (east north)
open Dipolar.Moments (threshold)
open Dipolar.PlaneKernel (Site)
open Dipolar.PlaneEnergy (energy)

namespace Dipolar.DiagonalPrice

def rate (μ : Measure Config) := -(pair μ east + pair μ north) / 2
def misses (n : ℕ) := bad (listed threshold) (box n)

@[fun_prop] theorem cont : Continuous Accumulation.slope := by
  unfold Accumulation.slope
  fun_prop

theorem slope_mean (μ : Measure Config) [IsProbabilityMeasure μ] :
    (∫ x, Accumulation.slope x ∂μ) = rate μ := by
  unfold Accumulation.slope rate
  rw [integral_div,integral_neg,integral_add (pair_int _ _) (pair_int _ _)]
  rfl

theorem change (μ : Measure Config) (J L : ℝ) :
    energy μ J 0 = energy μ L 0 + 2*(J-L)*rate μ := by
  unfold energy PlaneEnergy.bulk rate east north
  ring

end Dipolar.DiagonalPrice
