module

public import Thermal.PairReading

/-!
# Physical supporting slopes at a temperature-dependent exchange

Use coordinates b and b(J−J₀). Pair averages give a supporting
plane for the pressure in those coordinates. The energy in the
first component is evaluated at the fixed reference exchange.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory
open Thermal.Specification Thermal.Grid Thermal.Pure Thermal.SquareSignal Thermal.WeakLimit
open Thermal.PairReading Thermal.BlockSupport Thermal.JointPressure
open Thermal.Periodic
namespace Thermal.SupportVector

def offset (J₀ b J : ℝ) := b*(J-J₀)

variable {J₀ b g J K : ℝ} {μ : Law Plane} {H : ℕ}

variable {s₀ : ℝ} (hs : ((2:ℕ):ℝ) < s₀)

theorem row (J₀ b g J K : ℝ) (i : Plane) (x : State) :
    rowGain (scaled (inversePower hs J) b) (scaled (inversePower hs K) g) i x =
      (g-b)*(-Specification.row (inversePower hs J₀) i x/2) + (offset J₀ g K - offset J₀ b J)*signal x i := by
  have h (t : ℝ) : (Specification.row (inversePower hs J₀) i x - Specification.row (inversePower hs t) i x) / 2 =
      (t-J₀)*signal x i := gain_eq hs J₀ t i x
  rw [rowGain,row_scale,row_scale,offset,offset]
  linear_combination g * h K - b * h J

theorem gain (J₀ b g J K : ℝ) (μ : Law Plane) (i : Plane) :
    (g-b)*localEnergy (inversePower hs J₀) μ i + (offset J₀ g K - offset J₀ b J)*localSignal μ i =
      ∫ x, rowGain (scaled (inversePower hs J) b) (scaled (inversePower hs K) g) i x ∂(μ : Measure State) := by
  let m := (μ : Measure State)
  have e : Integrable (fun x => signal x i) m :=
    (TiltedBudget.continuous_signal i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have z : Integrable (fun x => -Specification.row (inversePower hs J₀) i x/2) m :=
    (PairReading.integrable _ i μ).neg.div_const _
  simp only [row hs J₀ b g J K,integral_add (z.const_mul _) (e.const_mul _),integral_const_mul,
    integral_div,integral_neg,expected_row,expected_signal,m]

theorem tangent (J₀ : ℝ) (v : 0 < b) (y : 0 < g) (p : 0 < H)
    (u : IsGibbs (inversePower hs J) b μ) (s : invariant μ H) (K : ℝ) :
    pressure s₀ b J + ((g-b)*PairReading.energy (inversePower hs J₀) μ H +
      (offset J₀ g K - offset J₀ b J)*PairReading.response μ H) ≤ pressure s₀ g K := by
  let f := fun i => (g-b)*localEnergy (inversePower hs J₀) μ i + (offset J₀ g K - offset J₀ b J)*localSignal μ i
  have r : Repeats H f := by
    intro i t
    unfold f
    rw [location hs s i t,exchange s i t]
  have a := JointPressure.support hs v y (J := J) (K := K) u f
    (gain hs J₀ b g J K μ) p r
  simpa only [f,PairReading.energy,PairReading.response,ExchangeBox.average,sum_add_distrib,
    ← mul_sum,add_div,mul_div_assoc] using! a

end Thermal.SupportVector
