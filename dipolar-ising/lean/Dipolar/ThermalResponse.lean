module

public import Dipolar.ThermalSquares
public import Thermal.SignalCovariance

/-!
# The thermal response near each inverse-cube crossing

The variable K is the physical exchange. For every β > 0 some
translation-invariant Gibbs law attains the midpoint response. At every
such midpoint the location, local width proportions and two-point
function have simultaneous bounds. They do not distinguish a mixture
of two phases from a single phase with very long correlations.
-/

@[expose] public section
noncomputable section
open Thermal
open Thermal.Pure Thermal.SquareSignal Thermal.Patterns Thermal.TwoSignals
open Thermal.TiltedDensity Thermal.StationaryResponse Thermal.ResponseLayer
open Thermal.PeriodicDefects Thermal.SignalField Thermal.SignalCovariance
open Thermal.Crossing (separation)
open Dipolar.GibbsStability

namespace Dipolar.ThermalResponse

variable {h : ℕ} {t : Bool} {β K : ℝ} {μ : Law Plane}

def Midpoint (β : ℝ) (h : ℕ) (t : Bool) (K : ℝ) (μ : Law Plane) :=
  At β K μ ∧ response μ = middle h t

theorem price (p : 0 < h) (t : Bool) :
    ∃ κ : ℝ, 0 < κ ∧ Price h t (exchange t h) (stencil h) κ :=
  TwoSignals.price (crossing_cost p t) _

theorem exists_midpoint (p : 0 < h) (t : Bool) (temp : 0 < β) :
    ∃ K μ, Midpoint β h t K μ := by
  obtain ⟨κ,a,c⟩ := price p t
  obtain ⟨K,_,μ,w⟩ := ResponseLayer.half p c a.le temp
  exact ⟨K,μ,w⟩

theorem interval (p : 0 < h) (t : Bool) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ β : ℝ, 0 < β → ∀ τ : ℝ, 0 < τ → ∀ b : ℝ,
      StripeSignal.value h t + τ ≤ b → b ≤ StripeSignal.value (h+1) t - τ →
      (∃ K μ, At β K μ ∧ response μ = b) ∧
      ∀ K μ, At β K μ → response μ = b → |K-exchange t h| ≤ radius β κ τ := by
  obtain ⟨κ,a,c⟩ := price p t
  refine ⟨κ,a,fun β temp τ r b l u => ?_⟩
  obtain ⟨K,_,w⟩ := attain p c a.le temp r l u
  refine ⟨⟨K,w⟩,fun _ _ law e => ?_⟩
  exact location p c a.le temp r law (by rwa [e]) (by rwa [e])

theorem profile (p : 0 < h) (t : Bool) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ β : ℝ, 0 < β → ∀ K μ, Midpoint β h t K μ →
      |K-exchange t h| ≤ radius β κ (separation h / 2) ∧
      chance μ (both h t) (window h) 0 ≤ Real.exp (1-β*κ) ∧
      |chance μ (orbit h t) (window h) 0 - 1/2| ≤ 4 * Real.exp (1-β*κ) / separation h ∧
      ∀ i : Plane, |Mixing.cov μ (sample h t 0) (sample h t i) - level h| ≤
        (16 + 32 * distance i) * Real.exp (1-β*κ) := by
  obtain ⟨κ,a,c⟩ := price p t
  refine ⟨κ,a,fun β temp K μ b => ?_⟩
  have e : StripeSignal.value (h+1) t - StripeSignal.value h t = separation h :=
    StripeSignal.gap p t
  have u := b.2
  rw [middle] at u
  exact ⟨location p c a.le temp (half_pos (TwoSignals.positive p)) b.1
      (by linarith only [u,e]) (by linarith only [u,e]),
    LayerOrder.density p c temp b.1 (LayerOrder.center p b.2),
    LayerOrder.half p c temp b.1 b.2,centered p c temp b.1 b.2⟩

theorem selection (p : 0 < h) (t : Bool) (S : Finset Plane) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ β : ℝ, 0 < β → ∀ K : ℝ,
      (4+separation h) * |K-exchange t h| ≤ κ/2 → ∀ μ, At β K μ → ∀ i : Plane,
      β * |K-exchange t h| * separation h *
        chance μ (orbit (width h (K-exchange t h)) t) S i ≤ Real.exp (-(β*κ/2)) := by
  obtain ⟨κ,a,c⟩ := TwoSignals.price (crossing_cost p t) S
  exact ⟨κ,a,fun _ temp _ small _ law i => TwoSignals.exponential p c temp small law.1 law.2 i⟩

end Dipolar.ThermalResponse
