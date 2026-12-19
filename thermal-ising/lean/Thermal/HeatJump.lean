module

public import Thermal.PowerJump

/-!
# A test for latent heat at fixed exchange

The physical energy is the negative of the temperature reading of the
pressure at fixed exchange. Two different energies in periodic Gibbs
states force a corner of the dimensionless pressure in inverse temperature.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Finset
open Thermal.Specification Thermal.Grid Thermal.Pure Thermal.WeakLimit Thermal.JointPressure
open Thermal.BlockSupport Thermal.ExchangeBox Thermal.Periodic Thermal.SquareSignal
open Thermal.PairReading Thermal.SupportVector
namespace Thermal.HeatJump

variable {J b : ℝ} {μ ν : Law Plane} {H K : ℕ}

def density (J : ℝ) (μ : Law Plane) (H : ℕ) := -PairReading.energy (dipolar J) μ H
def jump (J b : ℝ) := derivWithin (fun t => pressure 3 t J) (Ioi b) b -
  derivWithin (fun t => pressure 3 t J) (Iio b) b

theorem temperature_convex (J : ℝ) : ConvexOn ℝ (Ioi 0) (fun t => pressure 3 t J) :=
  PowerJump.temperature_convex (p := 3) (by norm_num) J

theorem support (v : 0 < b) (p : 0 < H) (u : IsGibbs (dipolar J) b μ)
    (s : invariant μ H) :
    derivWithin (fun t => pressure 3 t J) (Iio b) b ≤ -density J μ H ∧
      -density J μ H ≤ derivWithin (fun t => pressure 3 t J) (Ioi b) b :=
  PowerJump.support (p := 3) (by norm_num) v p u s

theorem lower (v : 0 < b) (p : 0 < H) (q : 0 < K)
    (u : IsGibbs (dipolar J) b μ) (w : IsGibbs (dipolar J) b ν)
    (s : invariant μ H) (t : invariant ν K) :
    |density J ν K - density J μ H| ≤ jump J b :=
  PowerJump.lower (p := 3) (by norm_num) v p q u w s t

theorem change (J₀ J : ℝ) (μ : Law Plane) (H : ℕ) :
    density J μ H = -PairReading.energy (dipolar J₀) μ H - (J-J₀)*response μ H :=
  PowerJump.change (p := 3) (by norm_num) J₀ J μ H

end Thermal.HeatJump
