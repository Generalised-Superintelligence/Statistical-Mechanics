module

public import Lattice.ChargeLimit
public import Lattice.TraceLimit

/-! A uniformly derivative-bounded family of tied-layer test functionals. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
open Lattice.Symbol Lattice.SiteChange Lattice.LayerTransfer
namespace Lattice.ChargeLimit

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

/-- The trace response to the finite batch of new sites, linear in the test. -/
def functional (ha : Occupation a) (A E : Finset (d → ℤ)) : Functional where
  toFun f := SiteTrace.trace ha f (A ∪ E) - SiteTrace.trace ha f A
  map_add' f g := by
    simp only [Pi.add_def,SiteTrace.trace_add]
    ring
  map_smul' c f := by
    simp only [Pi.smul_def,smul_eq_mul,SiteTrace.trace_smul,RingHom.id_apply]
    ring

theorem functional_apply (ha : Occupation a) (A E : Finset (d → ℤ)) (f : Test) :
    functional ha A E f = SiteTrace.trace ha f (A ∪ E) - SiteTrace.trace ha f A := rfl

/-- The derivative bound is independent of the old mask's size or shape. -/
theorem functional_bound (ha : Occupation a) (A E : Finset (d → ℤ))
    (dis : Disjoint A E) : DerivativeBound (functional ha A E) E.card := by
  intro f g z h
  let C := ∫ t in Ioc (0:ℝ) 1, |g t|
  have e := SiteChange.extend (q := SiteTrace.trace ha f) (F := A ∪ E) (w := fun _ => C)
    (fun _ _ B _ hx => InsertionBound.trace_insert ha h.1 (TraceLimit.primitive_eq h z.1) B _ hx)
    (Finset.subset_union_left : A ⊆ A ∪ E) (Finset.Subset.refl (A ∪ E))
  have hE : (A ∪ E) \ A = E := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_sdiff.mp hx with ⟨hx,hA⟩
      exact (Finset.mem_union.mp hx).resolve_left hA
    · intro hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right A hx,fun hA => Finset.disjoint_left.mp dis hA hx⟩
  rw [hE,Finset.sum_const,nsmul_eq_mul] at e
  simpa only [functional_apply] using e

variable [LinearOrder d]

theorem functional_tendsto_of_rule (ha : Occupation a) (f : Test)
    (r : LocalRule.Rule (SiteTrace.trace ha f))
    {φ : (d → ℤ) →+ ℝ} {c : ℝ} {A : ℕ → Finset (d → ℤ)}
    (m : InsertionLimit.Matches A {x | φ x < c}) (E : Finset (d → ℤ))
    (level : ∀ x ∈ E, φ x = c) (dis : ∀ n, Disjoint (A n) E) :
    Tendsto (fun n => functional ha (A n) E f) atTop (𝓝 (TiedLayer.charge r.γ φ E)) :=
  charge_tendsto r m E level dis

theorem functional_tendsto (ha : Occupation a) {f : Test}
    (h : AC f) (z : ZeroBoundary f)
    {φ : (d → ℤ) →+ ℝ} {c : ℝ} {A : ℕ → Finset (d → ℤ)}
    (m : InsertionLimit.Matches A {x | φ x < c}) (E : Finset (d → ℤ))
    (level : ∀ x ∈ E, φ x = c) (dis : ∀ n, Disjoint (A n) E) :
    Tendsto (fun n => functional ha (A n) E f) atTop
      (𝓝 (TiedLayer.charge (TraceLimit.trace_rule_AC ha h z).γ φ E)) :=
  functional_tendsto_of_rule ha f (TraceLimit.trace_rule_AC ha h z) m E level dis

#print axioms functional_bound
#print axioms functional_tendsto

end Lattice.ChargeLimit
