module

public import Lattice.WindowTestsAlgebra

/-! Window comparison rules for zero-temperature entropy and variance. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
open Lattice.Symbol Lattice.LayerTransfer Lattice.LocalRule
open Continuum.Renyi (entropy)
namespace Lattice.WindowTests

variable {d : Type*} [Fintype d] [LinearOrder d] {S : Set (UnitAddTorus d)}
  {m : MeasurableSet S}

def varianceRule (m : MeasurableSet S) :
    Rule (SiteTrace.trace (sea m) LayerTransfer.variance) :=
  TraceLimit.trace_rule (sea m) variance_primitive variance_zero

theorem entropy_vacancy (m : MeasurableSet S) {α : ℝ} (hα : 0 < α)
    (r : Rule (SiteTrace.trace (sea m) (entropy α))) (φ : (d → ℤ) →+ ℝ) :
    r.γ (OrderCost.lower φ) = 0 :=
  OrderBulk.vacancy m (TraceLimit.primitive_continuousOn (TraceLimit.entropy_primitive hα))
    (InsertionTest.zero hα) (InsertionTest.one hα) r φ

theorem variance_vacancy (m : MeasurableSet S)
    (r : Rule (SiteTrace.trace (sea m) LayerTransfer.variance)) (φ : (d → ℤ) →+ ℝ) :
    r.γ (OrderCost.lower φ) = 0 :=
  OrderBulk.vacancy m variance_smooth.continuous.continuousOn
    variance_zero.1 variance_zero.2 r φ

/-- The ordered vacancy and nonnegative tied-layer floor needed for the
entropy-minus-variance comparison. -/
theorem entropy_minus_variance (tests : ChargeComparison.Tested m)
    {α : ℝ} (hα : 0 < α) :
    ∃ r : Rule (fun A => SiteTrace.trace (sea m) (entropy α) A -
        SiteTrace.trace (sea m) LayerTransfer.variance A),
      (∀ φ, r.γ (OrderCost.lower φ) = 0) ∧ WindowMean.Floor r.γ 0 := by
  let re := TraceLimit.entropy_trace_rule (sea m) hα
  let rv := varianceRule m
  refine ⟨subRule re rv, ?_, ?_⟩
  · intro φ
    change re.γ (OrderCost.lower φ) - rv.γ (OrderCost.lower φ) = 0
    rw [entropy_vacancy m hα re,variance_vacancy m rv,sub_self]
  · intro φ c E level
    rw [subCharge]
    have h := ChargeComparison.lower tests hα re rv φ E level
    simpa only [mul_zero,neg_zero,sub_nonneg] using h

/-- A scaled variance-minus-entropy rule has arbitrarily small negative
floor per tied site, uniformly over the layer's position and size. -/
theorem scaled_variance_minus_entropy (tests : ChargeComparison.Tested m)
    {α : ℝ} (hα : 0 < α) {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ r : Rule (fun A => M*SiteTrace.trace (sea m) LayerTransfer.variance A -
        SiteTrace.trace (sea m) (entropy α) A),
      (∀ φ, r.γ (OrderCost.lower φ) = 0) ∧ WindowMean.Floor r.γ ε := by
  let re := TraceLimit.entropy_trace_rule (sea m) hα
  let rv := varianceRule m
  obtain ⟨M,hM,H⟩ := ChargeComparison.additive tests hα re rv he
  refine ⟨M,hM,subRule (smulRule rv M hM) re,?_ ,?_⟩
  · intro φ
    change M*rv.γ (OrderCost.lower φ) - re.γ (OrderCost.lower φ) = 0
    rw [variance_vacancy m rv,entropy_vacancy m hα re,mul_zero,sub_self]
  · intro φ c E level
    rw [subCharge,smulCharge]
    have b := H φ E c level
    linarith [(le_abs_self (TiedLayer.charge re.γ φ E)).trans b]

/-- The variance rule has the same ordered vacancy and zero floor. -/
theorem variance_rule (tests : ChargeComparison.Tested m) :
    ∃ r : Rule (SiteTrace.trace (sea m) LayerTransfer.variance),
      (∀ φ, r.γ (OrderCost.lower φ) = 0) ∧ WindowMean.Floor r.γ 0 := by
  refine ⟨varianceRule m, variance_vacancy m _, ?_⟩
  intro φ c E level
  simpa only [mul_zero,neg_zero] using ChargeComparison.variance_charge_nonneg tests (varianceRule m) φ E level

#print axioms entropy_minus_variance
#print axioms scaled_variance_minus_entropy
#print axioms variance_rule

end Lattice.WindowTests
