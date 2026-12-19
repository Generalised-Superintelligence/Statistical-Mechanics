module

public import Thermal.ResponseInterval

/-!
# An exponentially narrow interval of exchange responses

At a fixed tie the two reference energies coincide. Testing against
both gives two inequalities in the same physical pressure convention.
Every response a fixed positive distance from the endpoints is attained,
and *every* exchange attaining it satisfies the same location bound.
-/

@[expose] public section
noncomputable section
open Real Set Thermal.Specification Thermal.SquareSignal Thermal.Pure Thermal.Patterns
open Thermal.StripeSignal Thermal.PeriodicDefects Thermal.LocalSignal Thermal.TwoSignals
open Thermal.TiltedDensity Thermal.StationaryResponse Thermal.CodedPressure
open Thermal.Crossing (separation)

namespace Thermal.ResponseLayer

variable {h : ℕ} {t : Bool} {J K β κ τ b : ℝ} {S : Finset Plane} {μ : Law Plane}

def error (β κ : ℝ) := exp (-(β*κ)) / β
def radius (β κ τ : ℝ) := error β κ / τ
def middle (h : ℕ) (t : Bool) := (value h t + value (h+1) t) / 2

theorem positive (temp : 0 < β) (r : 0 < τ) (κ : ℝ) : 0 < radius β κ τ := by
  unfold radius error
  positivity

theorem signals (p : 0 < h) (cost : Price h t J S κ) (z : 0 ≤ κ)
    (temp : 0 < β) (law : At β K μ) :
    (K-J) * (value h t - response μ) ≤ error β κ ∧
    (K-J) * (value (h+1) t - response μ) ≤ error β κ := by
  have a (q : State) (v : both h t q) :
      (K-J) * (read (period h) q - response μ) ≤ error β κ := by
    have e := TiltedDensity.estimate temp (period_pos p) v (fun _ k => common p k)
      (S := neighborhood h S) cost le_rfl z law.1 law.2
    rw [zero_mul,zero_add,sub_zero] at e
    exact e.trans (CodedPressure.exponential temp κ)
  have y := a (stripe h t) (Or.inl (reference _ _))
  have x := a (stripe (h+1) t) (Or.inr (reference _ _))
  rw [lower p (reference h t)] at y
  rw [upper p (reference (h+1) t)] at x
  exact ⟨y,x⟩

theorem sides (p : 0 < h) (cost : Price h t J S κ) (z : 0 ≤ κ)
    (temp : 0 < β) (r : 0 < τ) :
    (∀ μ, At β (J-radius β κ τ) μ → response μ ≤ value h t + τ) ∧
    (∀ μ, At β (J+radius β κ τ) μ → value (h+1) t - τ ≤ response μ) := by
  have a := positive temp r κ
  have b : radius β κ τ * τ = error β κ := div_mul_cancel₀ _ r.ne'
  constructor
  · intro μ w
    apply le_of_mul_le_mul_left _ a
    linarith only [b,(signals p cost z temp w).1]
  · intro μ w
    apply le_of_mul_le_mul_left _ a
    linarith only [b,(signals p cost z temp w).2]

theorem location (p : 0 < h) (cost : Price h t J S κ) (z : 0 ≤ κ)
    (temp : 0 < β) (r : 0 < τ) (law : At β K μ)
    (l : value h t + τ ≤ response μ) (u : response μ ≤ value (h+1) t - τ) :
    |K-J| ≤ radius β κ τ := by
  apply (le_div_iff₀ r).mpr
  rcases le_total J K with e|e
  · rw [abs_of_nonneg (sub_nonneg.mpr e)]
    exact (mul_le_mul_of_nonneg_left (by linarith only [u]) (sub_nonneg.mpr e)).trans
      (signals p cost z temp law).2
  · rw [abs_of_nonpos (sub_nonpos.mpr e)]
    have v : τ ≤ response μ - value h t := by linarith only [l]
    linarith only [(signals p cost z temp law).1,
      mul_le_mul_of_nonneg_left v (sub_nonneg.mpr e)]

theorem attain (p : 0 < h) (cost : Price h t J S κ) (z : 0 ≤ κ)
    (temp : 0 < β) (r : 0 < τ) (l : value h t + τ ≤ b) (u : b ≤ value (h+1) t - τ) :
    ∃ K, |K-J| ≤ radius β κ τ ∧ ∃ μ, At β K μ ∧ response μ = b := by
  obtain ⟨a,c⟩ := sides p cost z temp r
  have e := positive temp r κ
  obtain ⟨K,⟨x,y⟩,m⟩ := ResponseInterval.intermediate
    (show J-radius β κ τ ≤ J+radius β κ τ by linarith)
    (fun ν f => (a ν f).trans l) (fun ν f => u.trans (c ν f))
  exact ⟨K,abs_le.mpr ⟨by linarith only [x],by linarith only [y]⟩,m⟩

theorem half (p : 0 < h) (cost : Price h t J S κ) (z : 0 ≤ κ) (temp : 0 < β) :
    ∃ K, |K-J| ≤ radius β κ (separation h / 2) ∧
      ∃ μ, At β K μ ∧ response μ = middle h t := by
  have e : value (h+1) t - value h t = separation h := gap p t
  apply attain p cost z temp (half_pos (TwoSignals.positive p))
  · unfold middle; linarith only [e]
  · unfold middle; linarith only [e]

end Thermal.ResponseLayer
