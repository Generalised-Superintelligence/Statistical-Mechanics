module

public import Lattice.RootBits
public import Lattice.RootBorel

/-!
# Replacing constant orders by measurable local orders in a weak limit
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical ENNReal NNReal
open Lattice.OrderCost Lattice.SiteChange Lattice.LocalRule
open Lattice.RootOrder Lattice.RootSlices
open Lattice.RootBorel Lattice.RootBits
namespace Lattice.RootSelect

variable {d : Type*} [Fintype d] [LinearOrder d]
  {q : Finset (d → ℤ) → ℝ} (r : Rule q)
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def delta (M : Pattern d) (z : State X d) :=
  contribution r M z.2.1 z.2.2.2 - contribution r M z.2.2.1 z.2.2.2

abbrev Height (d : Type*) := (d → ℤ) →+ ℝ

def mask (φ : Height d) : Pattern d := encode (lower φ)

def value (φ : X → Height d) (z : State X d) :=
  delta r (mask (φ z.1)) z

omit [MeasurableSpace X] [BorelSpace X] [LinearOrder d] in
theorem continuous_delta :
    Continuous (fun y : Pattern d × State X d => delta r y.1 y.2) := by
  exact (continuous_cost r continuous_fst (by fun_prop) (by fun_prop)).sub
    (continuous_cost r continuous_fst (by fun_prop) (by fun_prop))

omit [MeasurableSpace X] [BorelSpace X] in
theorem continuous_fixed (φ : Height d) :
    Continuous (value r (X := X) (fun _ => φ)) :=
  (continuous_delta r).comp (continuous_const.prodMk continuous_id)

omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [LinearOrder d] in
theorem cap (M : Pattern d) (z : State X d) : |delta r M z| ≤ 2*r.K := by
  have b (A V) : |contribution r M A V| ≤ r.K := by
    unfold contribution
    split
    · exact r.capped _
    · simpa using r.k0
  unfold delta
  refine (abs_sub _ _).trans ?_
  rw [two_mul]
  exact add_le_add (b _ _) (b _ _)

omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [LinearOrder d] in
theorem close {ε : ℝ} (he : 0 < ε) :
    ∃ N : Finset (d → ℤ), ∀ M P : Pattern d, (∀ i ∈ N, M i = P i) →
      ∀ z : State X d, |delta r M z - delta r P z| ≤ 2*ε := by
  obtain ⟨N,h⟩ := r.stable ε he
  refine ⟨N,?_⟩
  intro M P eq z
  have le (A V) : |contribution r M A V - contribution r P A V| ≤ ε := by
    unfold contribution
    split
    · exact h _ _ (fun i hi => by simp [eq i hi])
    · simpa using he.le
  unfold delta
  rw [sub_sub_sub_comm,two_mul]
  exact (abs_sub _ _).trans (add_le_add (le _ _) (le _ _))

variable [SecondCountableTopology X] {μ : Measure (State X d)} [IsFiniteMeasure μ]

theorem integrable {φ : X → Height d} (h : Measurable (fun x => mask (φ x))) :
    Integrable (value r φ) μ := by
  let _ : BorelSpace (Pattern d × Pattern d × Pattern d) := inferInstance
  let _ : BorelSpace (State X d) := Prod.borelSpace
  have m : Measurable (value r φ) :=
    (continuous_delta r).measurable.comp ((h.comp measurable_fst).prodMk measurable_id)
  exact Integrable.of_bound m.aestronglyMeasurable _ (Eventually.of_forall fun z =>
    by rw [Real.norm_eq_abs]; exact cap r _ _)

theorem replace {φ : X → Height d} (h : Measurable (fun x => mask (φ x)))
    (v : ∀ ψ, Vanishes μ Prod.fst
      (fun z => value r (fun _ => ψ) z - value r (fun _ => 0) z)) :
    ∫ z, value r φ z ∂μ = ∫ z, value r (fun _ => 0) z ∂μ := by
  let g := fun ψ z => value r (fun _ => ψ) z - value r (fun _ : X => 0) z
  have a (ψ) : Integrable (g ψ) μ :=
    (integrable r (φ := fun _ => ψ) measurable_const).sub
      (integrable r (φ := fun _ => 0) measurable_const)
  apply sub_eq_zero.mp
  rw [← integral_sub (integrable r h) (integrable r (φ := fun _ => 0) measurable_const)]
  apply tiny (C := 2 * μ.real univ)
  intro ε he
  obtain ⟨N,n⟩ := close (X := X) r he
  let idx := fun x (i : N) => mask (φ x) i
  have m : Measurable idx := measurable_pi_iff.mpr fun i => (measurable_pi_iff.mp h i)
  let rep := fun j : N → Bool =>
    if b : ∃ x, idx x = j then φ b.choose else (0 : Height d)
  have agrees (x : X) (i) (hi : i ∈ N) : mask (φ x) i = mask (rep (idx x)) i := by
    have b : ∃ y, idx y = idx x := ⟨x,rfl⟩
    rw [show rep (idx x) = φ b.choose by simp [rep,b]]
    exact congrFun b.choose_spec.symm (⟨i,hi⟩ : N)
  obtain ⟨int,zero⟩ := pieces (μ := μ) measurable_fst idx
    (fun i => measurableSet_eq_fun m measurable_const) (fun j => g (rep j))
    (fun j => a (rep j)) (fun j => v (rep j))
  rw [← sub_zero (∫ z, _ ∂μ),← zero,← integral_sub
    (f := fun z => value r φ z - value r (fun _ => 0) z)
    ((integrable r h).sub (integrable r (φ := fun _ => 0) measurable_const) :
      Integrable (fun z => value r φ z - value r (fun _ => 0) z) μ) int,
    ← Real.norm_eq_abs, mul_right_comm]
  apply norm_integral_le_of_norm_le_const
  filter_upwards with z
  rw [Real.norm_eq_abs]
  simp only [g,value,sub_sub_sub_cancel_right]
  exact n _ _ (agrees z.1) z

#print axioms replace

end Lattice.RootSelect
