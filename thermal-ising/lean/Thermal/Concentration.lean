module

public import Thermal.GibbsLimit

/-!
# From finite-volume pinning to distinct Gibbs measures

The box can depend on the finite set of observation sites. All observations
in that set must hold in the same box. No translation invariance, prescribed
exhaustion, or a priori infinite-volume probability law is assumed.
-/

@[expose] public section
noncomputable section
open MeasureTheory
namespace Thermal.Specification

variable {I : Type} [Countable I] [DecidableEq I] (P : Pair I) (β : ℝ)

def mismatch (q : Config I) (i : I) (x : Config I) : ℝ :=
  if x i = q i then 0 else 1

omit [Countable I] [DecidableEq I] in
theorem continuous_mismatch (q : Config I) (i : I) : Continuous (mismatch q i) :=
  (continuous_of_discreteTopology (f := fun b : Bool => if b = q i then (0 : ℝ) else 1)).comp
    (continuous_apply i)

def errorAt (q : Config I) (i : I) (μ : ProbabilityMeasure (Config I)) : ℝ :=
  ∫ x, mismatch q i x ∂(μ : Measure (Config I))

/-- A finite, simultaneous estimate on boxes. For instance, a uniform
contour bound in volumes with exterior q would suffice. -/
def Pinned (q : Config I) (ε : ℝ) : Prop :=
  ∀ A : Finset I, ∃ B : Finset I, A ⊆ B ∧
    ∀ i ∈ A, errorAt q i (finiteLaw P β B q) ≤ ε

theorem pinned_gibbs {q : Config I} {ε : ℝ} (pin : Pinned P β q ε) :
    ∃ μ : ProbabilityMeasure (Config I), IsGibbs P β μ ∧ ∀ i, errorAt q i μ ≤ ε := by
  let C (i : I) := {μ | balanced P β i μ} ∩ {μ | errorAt q i μ ≤ ε}
  have closed (i : I) : IsClosed (C i) :=
    (closed_balanced P β i).inter
      (isClosed_le (continuous_mean (continuous_mismatch q i)) continuous_const)
  obtain ⟨μ,_,h⟩ := isCompact_univ.inter_iInter_nonempty C closed (by
    intro A
    obtain ⟨B,sub,bound⟩ := pin A
    refine ⟨finiteLaw P β B q, Set.mem_univ _, Set.mem_iInter.mpr fun i =>
      Set.mem_iInter.mpr fun hi => ?_⟩
    exact ⟨finite_balanced P β q (sub hi), bound i hi⟩)
  exact ⟨μ, balanced_gibbs P β (fun i => (Set.mem_iInter.mp h i).1),
    fun i => (Set.mem_iInter.mp h i).2⟩

omit [DecidableEq I] in
theorem error_complement {q r : Config I} {i : I} (diff : q i ≠ r i)
    (μ : ProbabilityMeasure (Config I)) : errorAt q i μ + errorAt r i μ = 1 := by
  have point (x : Config I) : mismatch q i x + mismatch r i x = 1 := by
    unfold mismatch
    generalize q i = a, r i = b at *
    cases a <;> cases b <;> cases x i <;> simp_all
  have int (s : Config I) : Integrable (mismatch s i) (μ : Measure (Config I)) :=
    (continuous_mismatch s i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold errorAt
  rw [← integral_add (int q) (int r)]
  simp [point]

/-- Distinct candidate patterns with combined errors below one
give distinct laws. The conclusion retains the sitewise estimates. -/
theorem separated_gibbs {q r : Config I} {ε δ : ℝ}
    (hq : Pinned P β q ε) (hr : Pinned P β r δ) (small : ε + δ < 1) (diff : q ≠ r) :
    ∃ μ ν : ProbabilityMeasure (Config I), IsGibbs P β μ ∧ IsGibbs P β ν ∧ μ ≠ ν ∧
      (∀ i, errorAt q i μ ≤ ε) ∧ (∀ i, errorAt r i ν ≤ δ) := by
  obtain ⟨μ,hμ,a⟩ := pinned_gibbs P β hq
  obtain ⟨ν,hν,b⟩ := pinned_gibbs P β hr
  refine ⟨μ,ν,hμ,hν,?_,a,b⟩
  rintro rfl
  obtain ⟨i,hi⟩ := Function.ne_iff.mp diff
  exact (not_lt_of_ge (error_complement hi μ ▸ add_le_add (a i) (b i) : (1 : ℝ) ≤ ε + δ)) small

end Thermal.Specification
