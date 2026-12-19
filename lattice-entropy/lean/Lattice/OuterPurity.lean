module

public import Lattice.OuterPurityFunctional
public import Lattice.LayerSequence

/-! Vanishing atom responses imply vanishing entropy responses. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
open Lattice.Symbol Lattice.LayerTransfer
open Continuum.Renyi (entropy)
namespace Lattice.OuterPurity

/-- Every ordinary limit of a nonnegative AC test is zero for a uniformly
derivative-bounded sequence whose atom responses vanish. -/
theorem zero_limit (F : ℕ → Functional) {C : ℝ} (c : 0 ≤ C)
    (db : ∀ n, DerivativeBound (F n) C)
    (atoms : ∀ y u : ℝ, 0 < y → Tendsto (fun n => F n (PoissonTest.atom y u)) atTop (𝓝 0))
    {f : Test} (h : AC f) (z : ZeroBoundary f) (nn : Nonnegative f)
    {v : ℝ} (lim : Tendsto (fun n => F n f) atTop (𝓝 v)) : v = 0 := by
  obtain ⟨L,hL,agree⟩ := LayerSequence.exists_limit F C db
  have eq (y u : ℝ) (hy : 0 < y) := agree _ 0 (atoms y u hy)
  have p : AtomPositive L := fun y u hy => (eq y u hy).ge
  have pn : AtomPositive (-L) := by
    intro y u hy
    rw [LinearMap.neg_apply,eq y u hy,neg_zero]
  have dn : DerivativeBound (-L) C := by
    intro f g zf hf
    simpa only [LinearMap.neg_apply,abs_neg] using hL f g zf hf
  have v1 := positive_of_atoms L c hL p f h z nn
  have v2 := positive_of_atoms (-L) c dn pn f h z nn
  rw [agree f v lim] at v1
  rw [LinearMap.neg_apply,agree f v lim] at v2
  linarith

/-- Boundedness rules out divergence, while positivity for both signs of
the atom limits forces each convergent subsequence of the test response to zero. -/
theorem zero_tendsto (F : ℕ → Functional) {C : ℝ} (c : 0 ≤ C)
    (db : ∀ n, DerivativeBound (F n) C)
    (atoms : ∀ y u : ℝ, 0 < y → Tendsto (fun n => F n (PoissonTest.atom y u)) atTop (𝓝 0))
    {f : Test} (h : AC f) (z : ZeroBoundary f) (nn : Nonnegative f) :
    Tendsto (fun n => F n f) atTop (𝓝 0) := by
  obtain ⟨g,hg⟩ := h
  let B := C * ∫ t in Ioc (0:ℝ) 1, |g t|
  have hb (n : ℕ) : |F n f| ≤ B := db n _ _ z hg
  by_contra hn
  rw [Metric.tendsto_nhds] at hn
  push Not at hn
  obtain ⟨ε,he,bad⟩ := hn
  have freq : ∃ᶠ n in atTop, ε ≤ |F n f| := by
    simpa only [Real.dist_eq,sub_zero] using bad
  obtain ⟨φ,hφ,heavy⟩ := extraction_of_frequently_atTop freq
  obtain ⟨v, _, ψ, hψ, lim⟩ := (isCompact_Icc : IsCompact (Icc (-B) B)).tendsto_subseq
    (x := fun n => F (φ n) f) (fun n => abs_le.mp (hb (φ n)))
  have lim' : Tendsto (fun n => F (φ (ψ n)) f) atTop (𝓝 v) := lim
  have a : ε ≤ |v| := ge_of_tendsto' lim'.abs (fun n => heavy (ψ n))
  have eq := zero_limit (fun n => F (φ (ψ n))) c (fun n => db (φ (ψ n)))
    (fun y u hy => (atoms y u hy).comp (hφ.comp hψ).tendsto_atTop) ⟨g,hg⟩ z nn lim'
  rw [eq,abs_zero] at a
  exact (not_lt_of_ge a) he

variable {d : Type*} [Fintype d] {S₀ : Set (UnitAddTorus d)}

/-- A projection occupation's exterior increment is the negative of its
interior entropy once the atom identity is known for this exhaustion. -/
theorem entropy_zero (m : MeasurableSet S₀)
    (U : ℕ → Finset (d → ℤ)) (S : Finset (d → ℤ))
    (atoms : ∀ y u : ℝ, 0 < y →
      Tendsto (fun n => functional (sea m) (U n) S (PoissonTest.atom y u)) atTop (𝓝 0))
    {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n => functional (sea m) (U n) S (entropy α)) atTop (𝓝 0) :=
  zero_tendsto _ (show (0:ℝ) ≤ 2*S.card from by positivity)
    (fun n => functional_bound (sea m) (U n) S) atoms
    (TraceLimit.entropy_AC hα) (TraceLimit.entropy_zeroBoundary hα)
    (fun t ht => (variance_nonnegative t ht).trans (InsertionTest.variance hα ht))

theorem exterior_change (m : MeasurableSet S₀)
    (U : ℕ → Finset (d → ℤ)) (S : Finset (d → ℤ))
    (atoms : ∀ y u : ℝ, 0 < y →
      Tendsto (fun n => functional (sea m) (U n) S (PoissonTest.atom y u)) atTop (𝓝 0))
    {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n => SiteTrace.trace (sea m) (entropy α) (U n ∪ S) -
      SiteTrace.trace (sea m) (entropy α) (U n \ S)) atTop
      (𝓝 (-SiteTrace.trace (sea m) (entropy α) S)) := by
  have h := (entropy_zero m U S atoms hα).sub_const (SiteTrace.trace (sea m) (entropy α) S)
  simpa only [functional_apply,Continuum.Renyi.reflect,add_sub_cancel_right,zero_sub] using h

#print axioms zero_tendsto
#print axioms exterior_change

end Lattice.OuterPurity
