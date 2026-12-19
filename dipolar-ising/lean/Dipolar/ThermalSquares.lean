module

public import Dipolar.PhysicalLaw
public import Dipolar.WindowGlue

/-!
# Order on squares of exponentially growing side

Exclude just the accumulation exchange. A single separating window
controls squares of every size. In particular the probability of
failure is still exponentially small on an exponentially growing
length scale. Agreement means a single pattern on the whole square.
The estimate does not control an infinite square at fixed temperature.
-/

@[expose] public section
noncomputable section
open MeasureTheory Thermal.Pure Thermal.SquareSignal Thermal.Specification
open Thermal.PeriodicDefects Dipolar.PlaneKernel Dipolar.PatternTable Dipolar.SpectralLaw
open Dipolar.PhysicalLaw Dipolar.Moments

namespace Dipolar.ThermalSquares

variable {J : ℝ}

theorem area (n : ℕ) : TiledSquare.area n = ((n:ℝ)+1)^2 := by
  have e : (SpectralLaw.interval n).card = n+1 := by rw [SpectralLaw.interval,Int.card_Icc]; omega
  simp [TiledSquare.area,box,e,sq]

theorem all_sizes (a : J ≠ threshold) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ β : ℝ, 0 < β → ∀ K : ℝ, ∀ μ : Law Plane,
      IsGibbs (dipolar K) β μ → Invariant μ → ∀ n : ℕ,
      (transport μ).real (BlockTest.bad (listed J) (box n)) ≤
        ((n:ℝ)+1)^2 * (4 * β * |K-J| + Real.exp (1-β*κ)) := by
  obtain ⟨D,s⟩ := WindowGlue.distinguish (GroundStates.rows J).1
  obtain ⟨κ,h,w⟩ := bound a (WindowGlue.window D)
  refine ⟨κ,h,fun β temp K μ law inv n => ?_⟩
  have v := WindowGlue.probability (PatternTable.closed _ _) s (invariant inv) n
  rw [area] at v
  exact v.trans (mul_le_mul_of_nonneg_left (w β temp K μ law inv) (sq_nonneg _))

theorem exponential (a : J ≠ threshold) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ β : ℝ, 0 < β → ∀ μ : Law Plane,
      IsGibbs (dipolar J) β μ → Invariant μ → ∀ n : ℕ, n+1 ≤ Real.exp (β*κ/4) →
      (transport μ).real (BlockTest.bad (listed J) (box n)) ≤ Real.exp (1-β*κ/2) := by
  obtain ⟨κ,h,w⟩ := all_sizes a
  refine ⟨κ,h,fun β temp μ law inv n sz => ?_⟩
  have v := w β temp J μ law inv n
  rw [sub_self,abs_zero,mul_zero,zero_add] at v
  refine v.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) sz 2)
    (Real.exp_pos _).le).trans ?_)
  rw [sq,← Real.exp_add,← Real.exp_add]
  exact (Real.exp_le_exp.mpr (by linarith))

end Dipolar.ThermalSquares
