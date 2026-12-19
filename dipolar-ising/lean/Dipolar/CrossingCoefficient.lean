module

public import Dipolar.ThermalDisplacement
public import Dipolar.Coexistence

/-!
# Identification of the first term on any coexistence curve

A comparison at the larger of two error tolerances identifies the
exchanges before passing to the low-temperature limit.
-/

@[expose] public section
noncomputable section
open Finset Real Filter Topology Dipolar.PlaneKernel Dipolar.EdgeBoundary
open Dipolar.GibbsStability Dipolar.SpinCutoff Dipolar.ThermalInput
open Dipolar.LabelSlope Dipolar.CellHamiltonian Dipolar.UniformDeletion
open Dipolar.LevelDensity Dipolar.CellInsertion Dipolar.ThermalArc
open Thermal Thermal.FillingCode Thermal.FirstLevel Thermal.Arrhenius
open scoped Classical
open Dipolar.ThermalDisplacement Dipolar.Coexistence Thermal.TwinSlopes
namespace Dipolar.CrossingCoefficient

variable {h : ℕ} {t : Bool} {A γ ρ₀ ρ₁ a a' B B' β : ℝ} {c : Choice h t}
  {J w : ℝ → ℝ} {q₀ q₁ : Labels h t} {f : Pattern h t → Laws}

theorem identify (k : Coexistence.Curve h t a B J f) (v : Track c w a' B')
    (b : B < β) (b' : B' < β) :
    β*Crossing.separation h*(J β⁻¹ - exchange t h) = w β := by
  have y := k.positive.trans b
  have s := k.atTemperature β⁻¹ ⟨inv_pos.mpr y,(inv_lt_inv₀ y k.positive).mpr b⟩
  simp only [inv_inv] at s
  obtain ⟨_,i,⟨W,r⟩,_,_,_,u,_⟩ := s
  have p : PureCrossing.family h t β (J β⁻¹) (exp (-(a*β))) :=
    ⟨W,fun q => f q β,i,fun q => ⟨(r q).1,(r q).2.1⟩⟩
  obtain ⟨_,x,_,_,_,z⟩ := SmoothCrossing.at_point v b'
  have d : J β⁻¹ = coupling h t w β := by
    rcases le_total (exp (-(a*β))) (exp (-(a'*β))) with l|l
    · exact z _ (PureCrossing.enlarge p l)
    exact (u _ (PureCrossing.enlarge x l)).symm
  rw [d,coupling,ExpandingSquares.current,Crossing.shift,add_sub_cancel_left]
  exact mul_div_cancel₀ _ (mul_pos y (Crossing.separation_bounds c.pos).1).ne'

theorem coefficient (k : Coexistence.Curve h t a B J f) (p : 0 < γ)
    (v : 0 ≤ ρ₀) (s : 0 ≤ ρ₁) (u : kind q₀ = false) (j : kind q₁ = true)
    (z₀ : level c q₀ A γ ρ₀) (z₁ : level c q₁ A γ ρ₁) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ β in atTop,
      |exp (β*A) * (β*Crossing.separation h*(J β⁻¹ - exchange t h)) - (ρ₀-ρ₁)| ≤
        C * exp (-(β*r)) := by
  obtain ⟨w,a',B',l⟩ := track c
  have y : ∀ᶠ β in atTop, Good c β (w β) :=
    (eventually_gt_atTop B').mono (fun β b => l.tuned β b)
  obtain ⟨r,C,g,d,q⟩ := ThermalDisplacement.shift y p v s u j z₀ z₁
  refine ⟨r,C,g,d,?_⟩
  filter_upwards [q,eventually_gt_atTop B,eventually_gt_atTop B'] with β w b b'
  rw [identify k l b b']
  exact w

end Dipolar.CrossingCoefficient
