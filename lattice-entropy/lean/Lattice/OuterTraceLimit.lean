module

public import Lattice.InsertionLimit

/-!
# The trace change in the exterior of a finite set

A stable insertion rule controls deleting one site from an exhausting
sequence. Induction over the deleted set gives its exterior trace change
without fixing a particular exhaustion.
-/

@[expose] public section
noncomputable section
open Finset Set Filter Topology
open scoped Classical
open Lattice.SiteChange Lattice.LocalRule
namespace Lattice.OuterTrace

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {q q' : Finset G → ℝ}

/-- Every fixed site eventually belongs to an exhausting sequence. -/
def Exhausts (U : ℕ → Finset G) : Prop := ∀ i, ∀ᶠ n in atTop, i ∈ U n

omit [AddCommGroup G] [DecidableEq G] in
theorem exhausts_matches (U : ℕ → Finset G) :
    Exhausts U ↔ InsertionLimit.Matches U Set.univ := by
  unfold Exhausts InsertionLimit.Matches
  simp

/-- The relative trace after deleting the finite set from a larger sample. -/
def delta (q : Finset G → ℝ) (U S : Finset G) : ℝ := q (U \ S)-q U

theorem gamma_tendsto (r : Rule q) {P : ℕ → Set G} {Q : Set G}
    (m : ∀ i, ∀ᶠ n in atTop, i ∈ P n ↔ i ∈ Q) :
    Tendsto (fun n => r.γ (P n)) atTop (𝓝 (r.γ Q)) := by
  rw [Metric.tendsto_nhds]
  intro ε hp
  obtain ⟨N,hN⟩ := r.stable (ε/2) (by positivity)
  filter_upwards [(Finset.eventually_all N).mpr (fun i _ => m i)] with n hn
  rw [Real.dist_eq]
  exact (hN (P n) Q hn).trans_lt (by linarith)

private theorem removal_cost_tendsto (r : Rule q) {U : ℕ → Finset G}
    (hU : Exhausts U) (S : Finset G) (x : G) :
    Tendsto (fun n => cost q (U n \ insert x S) x) atTop
      (𝓝 (r.γ {t | x+t ∉ insert x S})) := by
  have m (i : G) : ∀ᶠ n in atTop,
      i ∈ view x (U n \ insert x S) ↔ i ∈ {t | x+t ∉ insert x S} := by
    filter_upwards [hU (x+i)] with n hn
    simp [view,hn]
  refine (gamma_tendsto r m).congr' (Eventually.of_forall fun n => ?_)
  exact (r.finite _ _ (by simp)).symm

omit [AddCommGroup G] in
private theorem delta_insert (U S : Finset G) (x : G)
    (hx : x ∉ S) (hu : x ∈ U) :
    delta q U (insert x S) =
      delta q U S - cost q (U \ insert x S) x := by
  have e : insert x (U \ insert x S) = U \ S := by
    ext i
    by_cases hi : i = x
    · subst i
      simp [hx,hu]
    · simp [Finset.mem_sdiff,hi]
  rw [delta,delta,cost,e]
  ring

private theorem limit_exists (r : Rule q) (S : Finset G) :
    ∃ a : ℝ, ∀ U : ℕ → Finset G, Exhausts U →
      Tendsto (fun n => delta q (U n) S) atTop (𝓝 a) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0,fun U _ => ?_⟩
    simp [delta]
  | @insert x S hx ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨a-r.γ {t | x+t ∉ insert x S},fun U hU => ?_⟩
    refine ((ha U hU).sub (removal_cost_tendsto r hU S x)).congr' ?_
    filter_upwards [hU x] with n hn
    exact (delta_insert (U n) S x hx hn).symm

variable [Countable G]

/-- The exterior trace change is defined through one exhaustion; the
following theorem identifies it for every pointwise exhaustion. -/
def outer (_r : Rule q) (S : Finset G) : ℝ :=
  atTop.limUnder (fun n => delta q (InsertionLimit.exhaust G n) S)

theorem outer_tendsto (r : Rule q) {U : ℕ → Finset G} (hU : Exhausts U)
    (S : Finset G) :
    Tendsto (fun n => q (U n \ S)-q (U n)) atTop (𝓝 (outer r S)) := by
  obtain ⟨a,ha⟩ := limit_exists r S
  have e : outer r S = a :=
    (ha (InsertionLimit.exhaust G) (fun i => InsertionLimit.exhaust_eventually i)).limUnder_eq
  rw [e]
  exact ha U hU

theorem outer_matches (r : Rule q) {U : ℕ → Finset G}
    (hU : InsertionLimit.Matches U Set.univ) (S : Finset G) :
    Tendsto (fun n => q (U n \ S)-q (U n)) atTop (𝓝 (outer r S)) :=
  outer_tendsto r ((exhausts_matches U).mpr hU) S

@[simp] theorem outer_empty (r : Rule q) : outer r ∅ = 0 := by
  refine tendsto_nhds_unique
    (outer_tendsto r (U := InsertionLimit.exhaust G)
      (fun i => InsertionLimit.exhaust_eventually i) ∅) ?_
  simp

/-- Insertion into the deleted set is removal from the exterior, evaluated
at the translated complementary pattern with the inserted site absent. -/
theorem cost_outer (r : Rule q) (S : Finset G) (x : G) (hx : x ∉ S) :
    cost (outer r) S x = -r.γ {t | x+t ∉ insert x S} := by
  let U := InsertionLimit.exhaust G
  have hU : Exhausts U := fun i => InsertionLimit.exhaust_eventually i
  have h₁ := outer_tendsto r hU (insert x S)
  have h₂ := outer_tendsto r hU S
  have hlim := h₂.sub (removal_cost_tendsto r hU S x)
  have e : Tendsto (fun n => q (U n \ insert x S)-q (U n)) atTop
      (𝓝 (outer r S-r.γ {t | x+t ∉ insert x S})) := by
    refine hlim.congr' ?_
    filter_upwards [hU x] with n hn
    exact (delta_insert (U n) S x hx hn).symm
  have eq := tendsto_nhds_unique h₁ e
  rw [cost,eq]
  ring

theorem pattern_cost_tendsto (r : Rule q) {P : Set G} (hP : 0 ∉ P) :
    Tendsto (fun n => cost q (InsertionLimit.approx P n) 0) atTop (𝓝 (r.γ P)) := by
  have m (i : G) : ∀ᶠ n in atTop, i ∈ view 0 (InsertionLimit.approx P n) ↔ i ∈ P := by
    filter_upwards [InsertionLimit.approx_matches hP i] with n hn
    simpa [view] using hn
  refine (gamma_tendsto r m).congr' (Eventually.of_forall fun n => ?_)
  exact (r.finite _ _ (InsertionLimit.approx_zero P n)).symm

/-- A uniform finite insertion bound transfers to all centered patterns,
including infinite complements, by finite approximation. -/
theorem gamma_difference (r : Rule q) (r' : Rule q') {M : ℝ}
    (h : ∀ S x, x ∉ S → |cost q S x-cost q' S x| ≤ M)
    {P : Set G} (hP : 0 ∉ P) : |r.γ P-r'.γ P| ≤ M := by
  refine le_of_tendsto' ((pattern_cost_tendsto r hP).sub
    (pattern_cost_tendsto r' hP)).abs ?_
  exact fun n => h (InsertionLimit.approx P n) 0 (InsertionLimit.approx_zero P n)

#print axioms outer_tendsto
#print axioms cost_outer
#print axioms gamma_difference

end Lattice.OuterTrace
