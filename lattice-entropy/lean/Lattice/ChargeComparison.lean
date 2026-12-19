module

public import Lattice.ChargeComparisonTested

/-! Comparison of all finite tied-layer entropy charges with variance. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Finset
open scoped Classical
open Lattice.Symbol Lattice.LayerTransfer Lattice.LocalRule
open Continuum.Renyi (entropy)
namespace Lattice.ChargeComparison

variable {d : Type*} [Fintype d] [LinearOrder d] {S : Set (UnitAddTorus d)}
  {m : MeasurableSet S}

theorem lower_zero (tests : Tested m) {f : Test}
    (h : AC f) (z : ZeroBoundary f)
    (dom : ∀ t ∈ Icc (0:ℝ) 1, variance t ≤ f t)
    (rf : Rule (SiteTrace.trace (sea m) f))
    (rv : Rule (SiteTrace.trace (sea m) variance))
    (φ : (d → ℤ) →+ ℝ) (E : Finset (d → ℤ)) (level : ∀ x ∈ E, φ x = 0) :
    TiedLayer.charge rv.γ φ E ≤ TiedLayer.charge rf.γ φ E := by
  obtain ⟨A,hA,dis,atoms⟩ := tests φ E level
  exact LayerSequence.lower _ E.card (by positivity)
    (fun n => ChargeLimit.functional_bound (sea m) (A n) E (dis n)) atoms h z dom
    (ChargeLimit.functional_tendsto_of_rule (sea m) f rf hA E level dis)
    (ChargeLimit.functional_tendsto_of_rule (sea m) variance rv hA E level dis)

/-- Every nonnegative test which dominates variance has a larger layer
charge than variance, even on a translated level. -/
theorem lower_of_domination (tests : Tested m) {f : Test}
    (h : AC f) (z : ZeroBoundary f)
    (dom : ∀ t ∈ Icc (0:ℝ) 1, variance t ≤ f t)
    (rf : Rule (SiteTrace.trace (sea m) f))
    (rv : Rule (SiteTrace.trace (sea m) variance))
    (φ : (d → ℤ) →+ ℝ) (E : Finset (d → ℤ)) {c : ℝ} (level : ∀ x ∈ E, φ x = c) :
    TiedLayer.charge rv.γ φ E ≤ TiedLayer.charge rf.γ φ E := by
  rcases E.eq_empty_or_nonempty with rfl|hne
  · simp [TiedLayer.charge]
  obtain ⟨F,hF,_,eq⟩ := zero_layer level hne
  rw [← eq rf.γ, ← eq rv.γ]
  exact lower_zero tests h z dom rf rv φ F hF

/-- A uniform additive comparison holds for every absolutely continuous
zero-boundary test and for every finite tied layer. -/
theorem additive_of_AC (tests : Tested m) {f : Test}
    (h : AC f) (z : ZeroBoundary f)
    (rf : Rule (SiteTrace.trace (sea m) f))
    (rv : Rule (SiteTrace.trace (sea m) variance))
    {ε : ℝ} (e : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (φ : (d → ℤ) →+ ℝ) (E : Finset (d → ℤ)) (c : ℝ),
      (∀ x ∈ E, φ x = c) →
      |TiedLayer.charge rf.γ φ E| ≤ M*TiedLayer.charge rv.γ φ E + ε*E.card := by
  obtain ⟨M,hM,H⟩ := LayerSequence.additive h z e
  refine ⟨M,hM,?_⟩
  intro φ E c level
  rcases E.eq_empty_or_nonempty with rfl|hne
  · simp [TiedLayer.charge]
  obtain ⟨F,hF,card,eq⟩ := zero_layer level hne
  obtain ⟨A,hA,dis,atoms⟩ := tests φ F hF
  have l := H F.card _ _ _ (by positivity)
    (fun n => ChargeLimit.functional_bound (sea m) (A n) F (dis n)) atoms
    (ChargeLimit.functional_tendsto_of_rule (sea m) f rf hA F hF dis)
    (ChargeLimit.functional_tendsto_of_rule (sea m) variance rv hA F hF dis)
  simpa only [eq,card] using l

theorem variance_charge_nonneg (tests : Tested m)
    (rv : Rule (SiteTrace.trace (sea m) variance))
    (φ : (d → ℤ) →+ ℝ) (E : Finset (d → ℤ)) {c : ℝ} (level : ∀ x ∈ E, φ x = c) :
    0 ≤ TiedLayer.charge rv.γ φ E := by
  rcases E.eq_empty_or_nonempty with rfl|hne
  · simp [TiedLayer.charge]
  obtain ⟨F,hF,_,eq⟩ := zero_layer level hne
  obtain ⟨A,hA,dis,atoms⟩ := tests φ F hF
  obtain ⟨L,_,pos,Agr⟩ := LayerSequence.exists_positive_limit _ F.card (by positivity)
    (fun n => ChargeLimit.functional_bound (sea m) (A n) F (dis n)) atoms
  have lim := ChargeLimit.functional_tendsto_of_rule (sea m) variance rv hA F hF dis
  have p := pos variance ⟨_,variance_primitive⟩ variance_zero variance_nonnegative
  rwa [Agr _ _ lim,eq] at p

/-- Rényi entropy dominates the variance charge on every finite tied layer. -/
theorem lower (tests : Tested m) {α : ℝ} (hα : 0 < α)
    (re : Rule (SiteTrace.trace (sea m) (entropy α)))
    (rv : Rule (SiteTrace.trace (sea m) variance))
    (φ : (d → ℤ) →+ ℝ) (E : Finset (d → ℤ)) {c : ℝ} (level : ∀ x ∈ E, φ x = c) :
    TiedLayer.charge rv.γ φ E ≤ TiedLayer.charge re.γ φ E :=
  lower_of_domination tests (TraceLimit.entropy_AC hα) (TraceLimit.entropy_zeroBoundary hα)
    (fun _ ht => InsertionTest.variance hα ht) re rv φ E level

/-- The entropy charge admits a uniform additive bound in terms of
the variance charge, including arbitrarily large and displaced layers. -/
theorem additive (tests : Tested m) {α : ℝ} (hα : 0 < α)
    (re : Rule (SiteTrace.trace (sea m) (entropy α)))
    (rv : Rule (SiteTrace.trace (sea m) variance))
    {ε : ℝ} (e : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (φ : (d → ℤ) →+ ℝ) (E : Finset (d → ℤ)) (c : ℝ),
      (∀ x ∈ E, φ x = c) →
      |TiedLayer.charge re.γ φ E| ≤ M*TiedLayer.charge rv.γ φ E + ε*E.card :=
  additive_of_AC tests (TraceLimit.entropy_AC hα) (TraceLimit.entropy_zeroBoundary hα) re rv e

#print axioms lower
#print axioms additive
#print axioms variance_charge_nonneg

end Lattice.ChargeComparison
