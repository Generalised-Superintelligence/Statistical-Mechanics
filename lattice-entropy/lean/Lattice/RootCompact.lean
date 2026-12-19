module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Weak subsequences of the finite measures of active sites
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical ENNReal NNReal
namespace Lattice.RootCompact

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetrizableSpace X] [CompactSpace X]

theorem extract [Nonempty X] {C : ℝ≥0} (μ : ℕ → FiniteMeasure X)
    (h : ∀ i, (μ i).mass ≤ C) :
    ∃ (ν : FiniteMeasure X) (p : ℕ → ℕ), StrictMono p ∧ Tendsto (μ ∘ p) atTop (𝓝 ν) := by
  obtain ⟨m,_,p,hp,u⟩ := isCompact_Icc.tendsto_subseq
    (x := fun i => (μ i).mass) (fun i => ⟨bot_le,h i⟩ : ∀ i, (μ i).mass ∈ Icc (0:ℝ≥0) C)
  obtain ⟨ρ,k,hk,t⟩ := CompactSpace.tendsto_subseq (fun i => (μ (p i)).normalize)
  have w := (u.comp hk.tendsto_atTop).smul
    ((ProbabilityMeasure.toFiniteMeasure_continuous.tendsto ρ).comp t)
  refine ⟨m • ρ.toFiniteMeasure,p ∘ k,hp.comp hk,w.congr ?_⟩
  exact fun i => (μ (p (k i))).self_eq_mass_smul_normalize.symm

omit [BorelSpace X] [MetrizableSpace X] in
theorem weak [OpensMeasurableSpace X] {μ : ℕ → FiniteMeasure X} {ν : FiniteMeasure X}
    (u : Tendsto μ atTop (𝓝 ν)) {f : X → ℝ} (h : Continuous f) :
    Tendsto (fun i => ∫ x, f x ∂(μ i : Measure X)) atTop (𝓝 (∫ x, f x ∂(ν : Measure X))) :=
  FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp u
    (BoundedContinuousFunction.mkOfCompact ⟨f,h⟩)

#print axioms extract

end Lattice.RootCompact
