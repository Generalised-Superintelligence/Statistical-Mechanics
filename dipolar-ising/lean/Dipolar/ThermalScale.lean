module

public import Dipolar.ThermalResponse
public import Thermal.ScaleLoss
public import Thermal.InverseResponse

/-!
# What is missing between large domains and an exchange transition?

At each inverse-cube crossing the halfway response singles out one
exchange at each positive inverse temperature. Up to an exponentially
large distance, little of the width variance is lost. A corner of the
pressure follows if some of that variance survives all larger scales.
-/

@[expose] public section
noncomputable section
open Thermal Thermal.Pure Thermal.SquareSignal Thermal.Patterns
open Thermal.TiltedDensity Thermal.StationaryResponse Thermal.ResponseLayer
open Thermal.SignalField Thermal.SignalVariance Thermal.PressureInterval
open Thermal.VarianceCriterion Thermal.BlockAverage Thermal.ScaleLoss
open Thermal.Crossing (separation)
open Dipolar.GibbsStability Dipolar.ThermalResponse

namespace Dipolar.ThermalScale

variable {h k : ℕ} {t : Bool} {β J c : ℝ} {μ : Law Plane}

def center (β : ℝ) (h : ℕ) (t : Bool) := InverseResponse.inverse β (middle h t)

theorem unique (p : 0 < h) (t : Bool) (temp : 0 < β) :
    ∀ J, (∃ μ, Midpoint β h t J μ) ↔ J = center β h t := by
  obtain ⟨K,ν,q⟩ := exists_midpoint p t temp
  have e : center β h t = K := InverseResponse.at_response temp ⟨ν,q⟩
  intro J
  constructor
  · rintro ⟨μ,u⟩
    exact (InverseResponse.at_response temp ⟨μ,u⟩).symm
  · rintro rfl; rw [e]; exact ⟨ν,q⟩

theorem stationary (p : 0 < h) (t : Bool) (temp : 0 < β) :
    realizes β (center β h t) (middle h t) := by
  obtain ⟨μ,q⟩ := (unique p t temp _).mpr rfl
  exact ⟨μ,q⟩

theorem location (p : 0 < h) (t : Bool) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ β : ℝ, 0 < β →
      |center β h t - exchange t h| ≤ radius β κ (separation h / 2) := by
  obtain ⟨κ,a,g⟩ := profile p t
  refine ⟨κ,a,fun β temp => ?_⟩
  obtain ⟨μ,q⟩ := (unique p t temp _).mpr rfl
  exact (g β temp _ μ q).1

theorem growing (p : 0 < h) (t : Bool) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ β : ℝ, 0 < β → ∀ J μ, Midpoint β h t J μ →
    ∀ k : ℕ, 0 < k →
      |variance μ (middle h t) (k*period h) - level h| ≤
        (48 + 128 * ((k:ℝ) * period h)) * Real.exp (1-β*κ) := by
  obtain ⟨κ,a,g⟩ := profile p t
  refine ⟨κ,a,fun β temp J μ law k r => ?_⟩
  exact (CellFluctuation.fluctuation p t r law.1.2).trans
    (mul_le_mul_of_nonneg_left (g β temp J μ law).2.1 (by positivity))

theorem budget (p : 0 < h) (t : Bool) (temp : 0 < β) (c : ℝ) :
    c ≤ spread β (center β h t) (middle h t) ↔
      ∃ μ, Midpoint β h t (center β h t) μ ∧
        (∑' j, loss μ (side (period h) j) 2) ≤ variance μ (middle h t) (period h) - c := by
  rw [ScaleLoss.test temp (period_pos p) (stationary p t temp)]
  simp only [Midpoint,and_assoc]

theorem jump_bound (p : 0 < h) (temp : 0 < β) (q : Midpoint β h t J μ)
    (saved : (∑' j, loss μ (side (period h) j) 2) ≤ variance μ (middle h t) (period h) - c) :
    2 * β * Real.sqrt c ≤ jump β J := by
  have e := (unique p t temp J).mp ⟨μ,q⟩
  subst J
  exact size temp ((sharp temp (stationary p t temp)).mpr
    ((budget p t temp c).mpr ⟨μ,q,saved⟩))

end Dipolar.ThermalScale
