module

public import Continuum.OffBandForm
public import Continuum.OffBandProjection

/-!
# The matrix entries of the compressed half-line defect
-/

@[expose] public section
noncomputable section
open MeasureTheory InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.Band (Dom)
open Continuum.RoundWindow (reference)
open Continuum.IntervalHalf (half)
open Continuum.HalfPhase (square Test)
open Continuum.OffBandLog (divided)
namespace Continuum.OffBandForm

theorem exterior_eq (f : Dom (reference ℝ)) (x : ℝ) :
    OffBandProjection.exterior f x = exteriorFormula f x := by
  unfold OffBandProjection.exterior exteriorFormula coefficient
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat]

theorem half_form (f g : Dom (reference ℝ)) (hf : Test f) (hg : Test g) :
    ⟪f,(half-half*half) g⟫_ℂ =
      ∫ pq : ℝ × ℝ, Complex.ofReal (divided pq.1 pq.2 / (4*Real.pi^2)) *
        (conj (f pq.1) * g pq.2) ∂square := by
  rw [OffBandProjection.form]
  simp_rw [exterior_eq]
  exact exterior_form f g hf hg

end Continuum.OffBandForm
