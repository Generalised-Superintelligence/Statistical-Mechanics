module

public import Lattice.TraceLimitExcess
public import Lattice.Cooling

/-! Rényi entropy and zero-temperature Fermi--Dirac limits. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Classical
open Lattice.Symbol Lattice.SiteChange Lattice.LayerTransfer Lattice.InsertionLimit
open Continuum.Renyi (entropy)
namespace Lattice.TraceLimit

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}
  {α : ℝ} {f : ℝ → ℝ}

theorem entropy_zeroBoundary (hα : 0 < α) : ZeroBoundary (entropy α) :=
  ⟨InsertionTest.zero hα,InsertionTest.one hα⟩

theorem entropy_primitive (hα : 0 < α) : Primitive (entropy α) (deriv (entropy α)) := by
  refine ⟨(InsertionTest.derivative_integrable hα).mono_set Ioc_subset_Icc_self, ?_⟩
  intro t ht
  simpa only [InsertionTest.zero hα,zero_add] using InsertionTest.integral_formula hα ht

theorem entropy_AC (hα : 0 < α) : AC (entropy α) := ⟨_,entropy_primitive hα⟩

def entropy_trace_rule (ha : Occupation a) (hα : 0 < α) :
    LocalRule.Rule (SiteTrace.trace ha (entropy α)) :=
  trace_rule ha (entropy_primitive hα) (entropy_zeroBoundary hα)

def entropy_excess_rule (ha : Occupation a) (hα : 0 < α) :
    LocalRule.Rule (SiteTrace.excess ha (entropy α)) :=
  excess_rule ha (entropy_primitive hα) (entropy_zeroBoundary hα)

theorem entropy_trace_rule_cap (ha : Occupation a) (hα : 0 < α) :
    (entropy_trace_rule ha hα).K = 2 * Real.log 2 := by
  change (∫ t in Ioc (0:ℝ) 1, |deriv (entropy α) t|) = _
  rw [setIntegral_congr_set Ioc_ae_eq_Icc,InsertionTest.total_variation hα]

theorem entropy_excess_rule_cap (ha : Occupation a) (hα : 0 < α) :
    (entropy_excess_rule ha hα).K = 2 * Real.log 2 := by
  change (∫ t in Ioc (0:ℝ) 1, |deriv (entropy α) t|) = _
  rw [setIntegral_congr_set Ioc_ae_eq_Icc,InsertionTest.total_variation hα]

theorem entropy_trace_uniform {b : ℕ → UnitAddTorus d → ℝ}
    (hb : ∀ n, Occupation (b n)) (ha : Occupation a)
    (lim : ∀ᵐ t, Tendsto (fun n => b n t) atTop (𝓝 (a t)))
    (hα : 0 < α) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ A : Finset (d → ℤ), ∀ x : d → ℤ, x ∉ A →
      |cost (SiteTrace.trace (hb n) (entropy α)) A x -
        cost (SiteTrace.trace ha (entropy α)) A x| ≤ ε :=
  trace_uniform hb ha lim (entropy_AC hα) (entropy_zeroBoundary hα) ε he

theorem entropy_excess_uniform {b : ℕ → UnitAddTorus d → ℝ}
    (hb : ∀ n, Occupation (b n)) (ha : Occupation a)
    (lim : ∀ᵐ t, Tendsto (fun n => b n t) atTop (𝓝 (a t)))
    (hα : 0 < α) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ A : Finset (d → ℤ), ∀ x : d → ℤ, x ∉ A →
      |cost (SiteTrace.excess (hb n) (entropy α)) A x -
        cost (SiteTrace.excess ha (entropy α)) A x| ≤ ε :=
  excess_uniform hb ha lim (entropy_AC hα) (entropy_zeroBoundary hα) ε he

variable {e : UnitAddTorus d → ℝ} {μ : ℝ}

theorem cooling_ae (null : volume {t | e t = μ} = 0) {T : ℕ → ℝ}
    (hT : Tendsto T atTop (𝓝[≥] 0)) :
    ∀ᵐ t, Tendsto (fun n => Cooling.occupation e μ (T n) t) atTop
      (𝓝 (filled (Cooling.seaSet e μ) t)) := by
  have off : ∀ᵐ t, e t ≠ μ := ae_iff.mpr (by simpa using null)
  exact off.mono fun t ht => (Cooling.pointwise ht).comp hT

/-- Uniform right-sided cooling limit for the trace insertion cost. -/
theorem cooling_trace_uniform (me : Measurable e) (null : volume {t | e t = μ} = 0)
    (h : AC f) (z : ZeroBoundary f) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ T in 𝓝[≥] (0:ℝ), ∀ A : Finset (d → ℤ), ∀ x : d → ℤ, x ∉ A →
      |cost (SiteTrace.trace (Cooling.valid me μ T) f) A x -
        cost (SiteTrace.trace (sea (Cooling.sea_meas me μ)) f) A x| ≤ ε := by
  let good := {T : ℝ | ∀ A : Finset (d → ℤ), ∀ x : d → ℤ, x ∉ A →
      |cost (SiteTrace.trace (Cooling.valid me μ T) f) A x -
        cost (SiteTrace.trace (sea (Cooling.sea_meas me μ)) f) A x| ≤ ε}
  change ∀ᶠ T in 𝓝[≥] (0:ℝ), T ∈ good
  apply (tendsto_principal (f := id)).mp
  apply tendsto_of_seq_tendsto
  intro T hT
  rw [tendsto_principal]
  exact trace_uniform (fun n => Cooling.valid me μ (T n)) (sea (Cooling.sea_meas me μ))
    (cooling_ae null hT) h z ε he

/-- Uniform right-sided cooling limit for the excess insertion cost. -/
theorem cooling_excess_uniform (me : Measurable e) (null : volume {t | e t = μ} = 0)
    (h : AC f) (z : ZeroBoundary f) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ T in 𝓝[≥] (0:ℝ), ∀ A : Finset (d → ℤ), ∀ x : d → ℤ, x ∉ A →
      |cost (SiteTrace.excess (Cooling.valid me μ T) f) A x -
        cost (SiteTrace.excess (sea (Cooling.sea_meas me μ)) f) A x| ≤ ε := by
  let good := {T : ℝ | ∀ A : Finset (d → ℤ), ∀ x : d → ℤ, x ∉ A →
      |cost (SiteTrace.excess (Cooling.valid me μ T) f) A x -
        cost (SiteTrace.excess (sea (Cooling.sea_meas me μ)) f) A x| ≤ ε}
  change ∀ᶠ T in 𝓝[≥] (0:ℝ), T ∈ good
  apply (tendsto_principal (f := id)).mp
  apply tendsto_of_seq_tendsto
  intro T hT
  rw [tendsto_principal]
  exact excess_uniform (fun n => Cooling.valid me μ (T n)) (sea (Cooling.sea_meas me μ))
    (cooling_ae null hT) h z ε he

theorem cooling_entropy_trace_uniform (me : Measurable e) (null : volume {t | e t = μ} = 0)
    (hα : 0 < α) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ T in 𝓝[≥] (0:ℝ), ∀ A : Finset (d → ℤ), ∀ x : d → ℤ, x ∉ A →
      |cost (SiteTrace.trace (Cooling.valid me μ T) (entropy α)) A x -
        cost (SiteTrace.trace (sea (Cooling.sea_meas me μ)) (entropy α)) A x| ≤ ε :=
  cooling_trace_uniform me null (entropy_AC hα) (entropy_zeroBoundary hα) ε he

theorem cooling_entropy_uniform (me : Measurable e) (null : volume {t | e t = μ} = 0)
    (hα : 0 < α) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ T in 𝓝[≥] (0:ℝ), ∀ A : Finset (d → ℤ), ∀ x : d → ℤ, x ∉ A →
      |cost (SiteTrace.excess (Cooling.valid me μ T) (entropy α)) A x -
        cost (SiteTrace.excess (sea (Cooling.sea_meas me μ)) (entropy α)) A x| ≤ ε :=
  cooling_excess_uniform me null (entropy_AC hα) (entropy_zeroBoundary hα) ε he

#print axioms entropy_trace_uniform
#print axioms entropy_excess_uniform
#print axioms entropy_trace_rule_cap
#print axioms entropy_excess_rule_cap
#print axioms cooling_entropy_trace_uniform
#print axioms cooling_entropy_uniform

end Lattice.TraceLimit
