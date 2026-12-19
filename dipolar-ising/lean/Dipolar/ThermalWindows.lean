module

public import Dipolar.GibbsStability
public import Thermal.PeriodicDefects

/-!
# Low-temperature concentration at the inverse-cube crossings

At any one of the crossings fix an arbitrary finite test. For every
translation-invariant Gibbs law the probability that neither width
fits that test is exponentially small in inverse temperature.
This controls local agreement with the union of orbits. It leaves
open how the Gibbs law divides its mass between the two widths.
-/

@[expose] public section
noncomputable section
open Thermal.Pure Thermal.Specification Thermal.SquareSignal Thermal.StripeSignal
open Thermal.Patterns Thermal.PeriodicDefects Dipolar.GibbsStability

namespace Dipolar.ThermalWindows

variable {h : ℕ}

/-- The same constant works for all Gibbs laws, sites and temperatures.
K is the exchange used inside the Gibbs specification. -/
theorem shifted (p : 0 < h) (t : Bool) (S : Finset Plane) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ β : ℝ, 0 < β → ∀ K : ℝ, ∀ μ : Law Plane,
      IsGibbs (dipolar K) β μ → Invariant μ → ∀ i : Plane,
      chance μ (both h t) S i ≤ 4 * β * |K-exchange t h| + Real.exp (1-β*κ) :=
  stable (period_pos p) (q := stripe h t) (Or.inl (reference h t))
    (fun _ ht => common p ht) (crossing_cost p t) S

theorem at_crossing (p : 0 < h) (t : Bool) (S : Finset Plane) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ β : ℝ, 0 < β → ∀ μ : Law Plane,
      IsGibbs (dipolar (exchange t h)) β μ → Invariant μ → ∀ i : Plane,
      chance μ (both h t) S i ≤ Real.exp (1-β*κ) := by
  obtain ⟨κ,a,w⟩ := shifted p t S
  refine ⟨κ,a,fun β temp μ law inv i => ?_⟩
  simpa only [sub_self,abs_zero,mul_zero,zero_add] using w β temp _ μ law inv i

end Dipolar.ThermalWindows
