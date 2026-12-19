module

public import Continuum.FourierContraction
public import Continuum.VarianceArea

/-!
# Geometric two-term expansion for the continuum trace

All bases have the same sum. The scale, the basis and its index set
are quantified after the error constant.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set FourierTransform Filter Topology
open scoped ComplexConjugate InnerProductSpace FourierTransform Pointwise
open Continuum.FiniteKernel Continuum.KernelProduct Continuum.CountKernel
open Continuum.FourierRows ContinuousLinearMap
open Continuum.Directions Continuum.VarianceArea Continuum.FourierTrace
namespace Continuum.TraceExpansion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D Γ : Set E}
variable {ι : Type*} {σ τ : Measure (Sphere E)} [IsFiniteMeasure σ] [IsFiniteMeasure τ]

theorem finite (b : Bornology.IsBounded D) (R : ℝ) : volume (R • D) < ⊤ :=
  (b.smul₀ R).measure_lt_top

def normalized (bd : Bornology.IsBounded D) (bg : Bornology.IsBounded Γ) (R : ℝ)
    (b : HilbertBasis ι ℂ (Space (R • D))) :=
  R / R ^ Module.finrank ℝ E * (∑' i, diagonal (fluctuation (finite bd R) bg.measure_lt_top) b i).re

theorem identity (a : MeasurableSet D) (m : MeasurableSet Γ)
    (bd : Bornology.IsBounded D) (bg : Bornology.IsBounded Γ) {R : ℝ}
    (b : HilbertBasis ι ℂ (Space (R • D))) :
    normalized bd bg R b = NumberVariance.normalized D Γ R := by
  rw [normalized,variance_trace _ _ _ (a.const_smul₀ R) m,Complex.ofReal_re]
  rfl

theorem expansion [Nontrivial E] (cd : Convex ℝ D) (od : IsOpen D)
    (bd : Bornology.IsBounded D) (nd : D.Nonempty)
    (cg : Convex ℝ Γ) (og : IsOpen Γ) (bg : Bornology.IsBounded Γ) (ng : Γ.Nonempty)
    (s : Normals D σ) (t : Normals Γ τ) :
    0 < logarithmic σ τ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      ∀ {I : Type*} (b : HilbertBasis I ℂ (Space (R • D))),
      Summable (diagonal (fluctuation (finite bd R) bg.measure_lt_top) b) ∧
      |normalized bd bg R b - (logarithmic σ τ * log R + coefficient D Γ σ τ)| ≤
        C / R^(1/3:ℝ) := by
  obtain ⟨z,C,c,u⟩ := VarianceArea.expansion cd od nd bd cg og bg ng s t
  refine ⟨z,C,c,fun R h I b => ?_⟩
  have m := od.measurableSet.const_smul₀ R
  refine ⟨(variance_sum _ _ b m og.measurableSet).summable,?_⟩
  rw [identity od.measurableSet og.measurableSet bd bg]
  exact u R h

end Continuum.TraceExpansion
