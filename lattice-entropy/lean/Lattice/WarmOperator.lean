module

public import Lattice.WarmOperatorCore
public import Lattice.WarmSeriesLimit
public import Lattice.WarmFiniteSeries
public import Lattice.OuterTrace
public import Lattice.WarmMomentThermal

@[expose] public section

noncomputable section
open Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical InnerProductSpace lp ComplexConjugate Lattice.WarmSeriesLimit ContDiff
open Lattice.Symbol Lattice.WarmCut
open Lattice.LatticeFourier (op)
open Continuum.TraceWeight (Represents)
open Continuum.Renyi (entropy)

namespace Lattice.WarmOperator

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

/-- For a uniformly interior occupation, the relative entropy of the
split and original infinite lattice operators has a trace weight.
Its value is exactly twice the exterior-corrected entropy. -/
theorem entropy_centered (ha : Occupation a) (E : Finset (d → ℤ))
    {α ρ : ℝ} (hα : 0 < α) (hρ : ρ < 1)
    (gap : ∀ t, |2*a t-1| ≤ ρ) :
    ∃ F : Operator (d → ℤ) →L[ℂ] ℂ,
      Represents
        (cfc (entropy α) ((2:ℝ)⁻¹ • (1+splitAt E (center ha))) -
          cfc (entropy α) (op ha)) F ∧
      F 1 = ((2*OuterTrace.entropyM ha hα E:ℝ):ℂ) := by
  let U : ℕ → Finset (d → ℤ) := fun n => E ∪ InsertionLimit.exhaust (d → ℤ) n
  have hU : OuterTrace.Exhausts U := by
    intro i
    exact (InsertionLimit.exhaust_eventually i).mono
      (fun _ hi => Finset.mem_union_right E hi)
  have incl (n : ℕ) : E ⊆ U n := Finset.subset_union_left
  have hρ₀ : 0 ≤ ρ := (abs_nonneg _).trans (gap 0)
  have hX := center_selfAdjoint ha
  have nb := center_bound ha hρ₀ gap
  obtain ⟨W,Wn,rep,repn,lim⟩ := WarmSeriesLimit.entropy_relative E (center ha) U hU hX nb hρ hα
  let q := fun n => SiteTrace.trace ha (entropy α) E +
    SiteTrace.trace ha (entropy α) (U n \ E) - SiteTrace.trace ha (entropy α) (U n)
  have eq (n : ℕ) : Wn n 1 = (q n : ℂ) :=
    WarmFiniteSeries.entropy_relative_identity ha E (U n) (incl n) hα hρ gap (repn n)
  have limR : Tendsto q atTop (𝓝 (2*OuterTrace.entropyM ha hα E)) := by
    refine ((OuterTrace.entropyM_tendsto ha hα hU E).const_mul (2:ℝ)).congr' ?_
    exact Eventually.of_forall fun n => by dsimp [q]; ring
  have limC : Tendsto (fun n => Wn n 1) atTop (𝓝 ((2*OuterTrace.entropyM ha hα E:ℝ):ℂ)) := by
    rw [funext eq]
    exact (Complex.continuous_ofReal.tendsto _).comp limR
  refine ⟨W,?_,tendsto_nhds_unique lim limC⟩
  unfold WarmSeriesLimit.relative at rep
  rwa [uncenter ha] at rep

/-- Equivalent form with the original occupation operator on both
sides of the spatial cut. -/
theorem entropy (ha : Occupation a) (E : Finset (d → ℤ))
    {α ρ : ℝ} (hα : 0 < α) (hρ : ρ < 1)
    (gap : ∀ t, |2*a t-1| ≤ ρ) :
    ∃ F : Operator (d → ℤ) →L[ℂ] ℂ,
      Represents (cfc (Continuum.Renyi.entropy α) (splitAt E (op ha)) -
        cfc (Continuum.Renyi.entropy α) (op ha)) F ∧
      F 1 = ((2*OuterTrace.entropyM ha hα E:ℝ):ℂ) := by
  have h := entropy_centered ha E hα hρ gap
  rwa [uncenter_split ha E] at h

/-- Every smooth periodic energy dispersion at strictly positive
temperature has the relative operator representation of its
exterior-corrected Rényi entropy. -/
theorem thermal_entropy {e : UnitAddTorus d → ℝ} {μ T : ℝ}
    (he : ContDiff ℝ ∞ (e ∘ Angular.wrap)) (hT : 0 < T)
    {α : ℝ} (hα : 0 < α) (E : Finset (d → ℤ)) :
    let ha := Cooling.valid (WarmMoment.measurable_of_smooth he) μ T
    ∃ F : Operator (d → ℤ) →L[ℂ] ℂ,
      Represents (cfc (Continuum.Renyi.entropy α) (splitAt E (op ha)) -
        cfc (Continuum.Renyi.entropy α) (op ha)) F ∧
      F 1 = ((2*OuterTrace.entropyM ha hα E:ℝ):ℂ) := by
  obtain ⟨ρ,hρ₀,hρ,gap⟩ := WarmMoment.thermal_gap (μ := μ) he hT
  exact entropy (Cooling.valid (WarmMoment.measurable_of_smooth he) μ T) E hα hρ gap

#print axioms entropy_centered
#print axioms entropy
#print axioms thermal_entropy

end Lattice.WarmOperator
