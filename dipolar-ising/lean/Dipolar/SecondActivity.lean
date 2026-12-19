module

public import Dipolar.OrdinaryDensity

/-!
# Comparison down to any exponent below twice the lowest energy

Choose the interaction cutoff before taking the low-temperature
limit. The detection window may grow as the exponent approaches
twice the minimum, but stays fixed in the temperature limit.
-/

@[expose] public section
noncomputable section
open Finset Real Filter Topology Dipolar.PlaneKernel Dipolar.EdgeBoundary
open Dipolar.GibbsStability Dipolar.SpinCutoff Dipolar.ThermalInput
open Dipolar.LabelSlope Dipolar.CellHamiltonian Dipolar.UniformDeletion
open Dipolar.CellInsertion Dipolar.ThermalArc
open Thermal Thermal.FillingCode Thermal.FirstLevel Thermal.Arrhenius
open scoped Classical
open Dipolar.ActivityCooling Dipolar.OuterTile Dipolar.SpinWindow
open Dipolar.ThermalDisplacement
open Dipolar.BoundaryBudget (mass)
open Thermal.ExponentialTransfer
namespace Dipolar.SecondActivity

variable {h m : ℕ} {t : Bool} {A B X Y α β a b r N p : ℝ} {c : Choice h t}
  {w R R₀ R₁ : ℝ → ℝ} {q q₀ q₁ : Labels h t}
variable {J : ℝ → ℝ} {f : Coexistence.Pattern h t → TwinSlopes.Laws}

theorem tighten (p : 0 < h) (t : Bool) {θ : ℝ} (d : 0 < θ) :
    ∃ c : Choice h t, mass (slow c + fast c) ≤ θ*c.κ := by
  obtain ⟨c⟩ := exists_choice p t
  have e := c.cost
  obtain ⟨B,k⟩ := MarkEnvelope.cutoff Exponent.cube c.n (lt_min (half_pos e) (mul_pos d e))
  obtain ⟨l,y⟩ := large (CoreFunctional.window c.n B)
  obtain ⟨a,u⟩ := SpinWindow.eventually (GroundStates.rows (exchange t h)).1 (SpinCutoff.closed h t)
  let m := max a (max l c.k)
  have v : a ≤ m := le_max_left ..
  have s : l ≤ m := (le_max_left ..).trans (le_max_right ..)
  have q : c.k ≤ m := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨i,j⟩ := lt_min_iff.mp (k B (Subset.refl _))
  exact ⟨⟨c.data,c.n,c.period,c.k,c.small,c.stencil_in,c.κ,c.cost,c.defect,B,i,m,q,
    u m v,y.trans (increase s)⟩,j.le⟩

theorem coefficient (v : Coexistence.Curve h t a b J f) (u : kind q₀ = false)
    (j : kind q₁ = true) (p : 0 < h)
    (n : 0 < A) (z : A ≤ B) (y : B < Y) (k : B < 2*A)
    (l₀ : ∀ c : Choice h t, EnergyList.Data c q₀ A Y R₀)
    (l₁ : ∀ c : Choice h t, EnergyList.Data c q₁ A Y R₁) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ β in atTop,
      |exp (β*B) * (β*Crossing.separation h*(J β⁻¹ - exchange t h) - (R₀ β - R₁ β))| ≤
        C * exp (-(β*r)) := by
  obtain ⟨θ,s,d⟩ := exists_between (div_pos (sub_pos.mpr k) n)
  have i : θ*A < 2*A-B := (lt_div_iff₀ n).mp d
  have e : θ ≤ 1 := (mul_le_mul_iff_left₀ n).mp (by linarith only [i,z])
  obtain ⟨c,t₀⟩ := tighten p t s
  obtain ⟨w,a',b',m⟩ := track c
  have g : ∀ᶠ β : ℝ in atTop, Good c β (w β) :=
    (eventually_gt_atTop b').mono (fun β x => m.tuned β x)
  obtain ⟨r,C,r₀,C₀,s₀⟩ := EnergyList.displacement g u j (l₀ c) (l₁ c) z y t₀ s.le e
    (by linarith only [i])
  refine ⟨r,C,r₀,C₀,?_⟩
  filter_upwards [s₀,eventually_gt_atTop b,eventually_gt_atTop b'] with β q i o
  rw [CrossingCoefficient.identify v m i o]
  exact q

end Dipolar.SecondActivity
