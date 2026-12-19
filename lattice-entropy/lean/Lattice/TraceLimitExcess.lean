module

public import Lattice.TraceLimit

/-! Bulk-subtracted insertion rules. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
open Lattice.Symbol Lattice.SiteChange Lattice.LayerTransfer Lattice.InsertionLimit
namespace Lattice.TraceLimit

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}
  {f g : ℝ → ℝ}

theorem primitive_continuousOn (h : Primitive f g) : ContinuousOn f (Icc (0:ℝ) 1) := by
  have k : IntegrableOn g (Icc (0:ℝ) 1) := h.1.congr_set_ae Ioc_ae_eq_Icc.symm
  exact (continuousOn_const.add (intervalIntegral.continuousOn_primitive k)).congr
    (fun x hx => h.2 x hx)

theorem bulk_tendsto {b : ℕ → UnitAddTorus d → ℝ}
    (hb : ∀ n, Occupation (b n)) (ha : Occupation a)
    (lim : ∀ᵐ t, Tendsto (fun n => b n t) atTop (𝓝 (a t)))
    (hf : ContinuousOn f (Icc (0:ℝ) 1)) :
    Tendsto (fun n => ∫ t, f (b n t)) atTop (𝓝 (∫ t, f (a t))) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hi (n : ℕ) := InsertionBound.bulk_integrable_continuous (hb n) hf
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => C)
  · exact Eventually.of_forall fun n => (hi n).aestronglyMeasurable
  · exact Eventually.of_forall fun n => ae_of_all _ (fun t => hC _ ((hb n).bounds t))
  · exact integrable_const C
  · filter_upwards [lim] with t ht
    exact (hf _ (ha.bounds t)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨ht,Eventually.of_forall fun n => (hb n).bounds t⟩)

theorem excess_cost (ha : Occupation a) (f : ℝ → ℝ) (A : Finset (d → ℤ))
    (x : d → ℤ) (hx : x ∉ A) :
    cost (SiteTrace.excess ha f) A x = cost (SiteTrace.trace ha f) A x - ∫ t, f (a t) := by
  unfold cost SiteTrace.excess
  rw [Finset.card_insert_of_notMem hx, Nat.cast_add,Nat.cast_one]
  ring

theorem excess_crossover {b : ℕ → UnitAddTorus d → ℝ}
    (hb : ∀ n, Occupation (b n)) (ha : Occupation a)
    (lim : ∀ᵐ t, Tendsto (fun n => b n t) atTop (𝓝 (a t)))
    (h : Primitive f g) (z : ZeroBoundary f) :
    Crossover (fun n => SiteTrace.excess (hb n) f) (SiteTrace.excess ha f) := by
  intro P hP A B hA hB mA mB
  have blim := (bulk_tendsto hb ha lim (primitive_continuousOn h)).sub_const (∫ t, f (a t))
  have tlim := trace_crossover hb ha lim h z P hP A B hA hB mA mB
  have u := tlim.sub blim
  simp only [sub_self] at u
  convert u using 1
  ext n
  rw [excess_cost _ _ _ _ (hA n),excess_cost _ _ _ _ (hB n)]
  ring

/-- Uniform convergence of the bulk-subtracted insertion cost. -/
theorem excess_uniform {b : ℕ → UnitAddTorus d → ℝ}
    (hb : ∀ n, Occupation (b n)) (ha : Occupation a)
    (lim : ∀ᵐ t, Tendsto (fun n => b n t) atTop (𝓝 (a t)))
    (h : AC f) (z : ZeroBoundary f) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ A : Finset (d → ℤ), ∀ x : d → ℤ, x ∉ A →
      |cost (SiteTrace.excess (hb n) f) A x - cost (SiteTrace.excess ha f) A x| ≤ ε := by
  obtain ⟨g,hg⟩ := h
  exact uniform (excess_crossover hb ha lim hg z) (fun n => excess_invariant (hb n) f)
    (excess_invariant ha f) ε he

/-- A stable local rule for bulk-subtracted insertion costs of a fixed symbol. -/
def excess_rule (ha : Occupation a) (h : Primitive f g) (z : ZeroBoundary f) :
    LocalRule.Rule (SiteTrace.excess ha f) :=
  InsertionLimit.rule
    (excess_crossover (fun _ => ha) ha (ae_of_all _ (fun _ => tendsto_const_nhds)) h z)
    (excess_invariant ha f) _ (variation_nonneg g)
    (fun _ A hA => InsertionBound.excess_insert ha h.1 (primitive_eq h z.1)
      (InsertionBound.bulk_integrable_continuous ha (primitive_continuousOn h)) A 0 hA)

def excess_rule_AC (ha : Occupation a) (h : AC f) (z : ZeroBoundary f) :
    LocalRule.Rule (SiteTrace.excess ha f) :=
  excess_rule ha h.choose_spec z

#print axioms excess_rule_AC
#print axioms excess_uniform
#print axioms excess_rule

end Lattice.TraceLimit
