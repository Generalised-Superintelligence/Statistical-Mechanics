module

public import Lattice.TraceLimitApprox

/-! Extension and uniform convergence for absolutely continuous insertion tests. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Polynomial
open scoped Classical
open Lattice.Symbol Lattice.SiteChange Lattice.LayerTransfer Lattice.InsertionLimit
namespace Lattice.TraceLimit

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}
  {f g : ℝ → ℝ}

theorem trace_invariant (ha : Occupation a) (f : ℝ → ℝ) : Invariant (SiteTrace.trace ha f) := by
  intro A x
  simpa only [add_comm x] using SiteTrace.trace_translate ha f A x

theorem excess_invariant (ha : Occupation a) (f : ℝ → ℝ) : Invariant (SiteTrace.excess ha f) := by
  intro A x
  simpa only [add_comm x] using SiteTrace.excess_translate ha f A x

theorem primitive_eq (h : Primitive f g) (z : f 0 = 0) :
    ∀ t ∈ Icc (0:ℝ) 1, f t = ∫ u in Ioc 0 t, g u := by
  intro t ht
  simpa only [z,zero_add] using h.2 t ht

theorem variation_nonneg (g : ℝ → ℝ) : 0 ≤ ∫ t in Ioc (0:ℝ) 1, |g t| :=
  integral_nonneg (fun _ => abs_nonneg _)

theorem trace_crossover {b : ℕ → UnitAddTorus d → ℝ}
    (hb : ∀ n, Occupation (b n)) (ha : Occupation a)
    (lim : ∀ᵐ t, Tendsto (fun n => b n t) atTop (𝓝 (a t)))
    (h : Primitive f g) (z : ZeroBoundary f) :
    Crossover (fun n => SiteTrace.trace (hb n) f) (SiteTrace.trace ha f) := by
  intro P hP A B hA hB mA mB
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨p,hp0,hp,hpapprox⟩ := polynomial_approx h z (ε := ε/4) (by positivity)
  have plim := polynomial_crossover hb ha lim p P hP A B hA hB mA mB
  filter_upwards [Metric.tendsto_nhds.mp plim (ε/4) (by positivity)] with n hn
  rw [Real.dist_eq,sub_zero] at hn ⊢
  let u := cost (SiteTrace.trace (hb n) f) (A n) 0
  let v := cost (SiteTrace.trace ha f) (B n) 0
  let u' := cost (SiteTrace.trace (hb n) p.eval) (A n) 0
  let v' := cost (SiteTrace.trace ha p.eval) (B n) 0
  have h1 : |u-u'| ≤ ε/4 := (InsertionBound.trace_insert_difference (hb n) h.1 hp.1
    (primitive_eq h z.1) (primitive_eq hp hp0) (A n) 0 (hA n)).trans hpapprox
  have h2 : |v-v'| ≤ ε/4 := (InsertionBound.trace_insert_difference ha h.1 hp.1
    (primitive_eq h z.1) (primitive_eq hp hp0) (B n) 0 (hB n)).trans hpapprox
  change |u-v| < ε
  change |u'-v'| < ε/4 at hn
  calc
    |u-v| ≤ |u-u'| + |u'-v| := abs_sub_le _ _ _
    _ ≤ |u-u'| + (|u'-v'|+|v'-v|) := add_le_add_right (abs_sub_le _ _ _) _
    _ < ε := by rw [abs_sub_comm v' v]; linarith

/-- Insertion costs converge uniformly over finite masks whenever occupation
symbols converge almost everywhere. The test is specified by its integrable derivative. -/
theorem trace_uniform {b : ℕ → UnitAddTorus d → ℝ}
    (hb : ∀ n, Occupation (b n)) (ha : Occupation a)
    (lim : ∀ᵐ t, Tendsto (fun n => b n t) atTop (𝓝 (a t)))
    (h : AC f) (z : ZeroBoundary f) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ A : Finset (d → ℤ), ∀ x : d → ℤ, x ∉ A →
      |cost (SiteTrace.trace (hb n) f) A x - cost (SiteTrace.trace ha f) A x| ≤ ε := by
  obtain ⟨g,hg⟩ := h
  exact uniform (trace_crossover hb ha lim hg z) (fun n => trace_invariant (hb n) f)
    (trace_invariant ha f) ε he

/-- The insertion rule on arbitrary occupation patterns for a fixed symbol. -/
def trace_rule (ha : Occupation a) (h : Primitive f g) (z : ZeroBoundary f) :
    LocalRule.Rule (SiteTrace.trace ha f) :=
  InsertionLimit.rule
    (trace_crossover (fun _ => ha) ha (ae_of_all _ (fun _ => tendsto_const_nhds)) h z)
    (trace_invariant ha f) _ (variation_nonneg g)
    (fun _ A hA => InsertionBound.trace_insert ha h.1 (primitive_eq h z.1) A 0 hA)

def trace_rule_AC (ha : Occupation a) (h : AC f) (z : ZeroBoundary f) :
    LocalRule.Rule (SiteTrace.trace ha f) :=
  trace_rule ha h.choose_spec z

#print axioms trace_rule_AC
#print axioms trace_uniform
#print axioms trace_rule

end Lattice.TraceLimit
