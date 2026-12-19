module

public import Lattice.InsertionLimit

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped Classical
open Lattice.SiteChange Lattice.LocalRule
namespace Lattice.InsertionLimit

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Countable G]

def patternCost (q₀ : Finset G → ℝ) (P : Set G) : ℝ :=
  atTop.limUnder (fun n => cost q₀ (approx P n) 0)

theorem pattern_tendsto {q : ℕ → Finset G → ℝ} {q₀ : Finset G → ℝ}
    (h : Crossover q q₀) (P : Set G) :
    Tendsto (fun n => cost q₀ (approx P n) 0) atTop (𝓝 (patternCost q₀ P)) := by
  apply CauchySeq.tendsto_limUnder
  rw [Metric.cauchySeq_iff]
  intro ε e
  obtain ⟨N, hN⟩ := target_modulus h (ε/2) (by positivity)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((Finset.eventually_all N).mpr (fun i _ => exhaust_eventually i))
  refine ⟨M, ?_⟩
  intro m hm n hn
  rw [Real.dist_eq]
  apply lt_of_le_of_lt (hN _ _ (approx_zero P m) (approx_zero P n) _) (by linarith)
  intro i hi
  simp only [approx, mem_filter, hM m hm i hi, hM n hn i hi, true_and]

theorem pattern_stable {q : ℕ → Finset G → ℝ} {q₀ : Finset G → ℝ}
    (h : Crossover q q₀) : Stable (patternCost q₀) := by
  intro ε e
  obtain ⟨N, hN⟩ := target_modulus h ε e
  refine ⟨N, ?_⟩
  intro P Q agree
  apply le_of_tendsto' ((pattern_tendsto h P).sub (pattern_tendsto h Q)).abs
  intro n
  apply hN _ _ (approx_zero P n) (approx_zero Q n)
  intro i hi
  simp only [approx, mem_filter, agree i hi]

theorem pattern_finite {q : ℕ → Finset G → ℝ} {q₀ : Finset G → ℝ}
    (h : Crossover q q₀) (A : Finset G) (hA : 0 ∉ A) :
    patternCost q₀ (A : Set G) = cost q₀ A 0 := by
  apply tendsto_nhds_unique (pattern_tendsto h _)
  apply tendsto_const_nhds.congr'
  filter_upwards [(Finset.eventually_all A).mpr (fun i _ => exhaust_eventually i)] with n hn
  have eq : approx (A : Set G) n = A := by
    ext i
    simp only [approx, mem_filter, mem_coe]
    constructor
    · exact fun a => a.2.1
    · exact fun a => ⟨hn i a, a, fun e => hA (e ▸ a)⟩
  rw [eq]

omit [Countable G] in
theorem cap_target {q : ℕ → Finset G → ℝ} {q₀ : Finset G → ℝ}
    (h : Crossover q q₀) {K : ℝ} (b : ∀ n A, 0 ∉ A → |cost (q n) A 0| ≤ K)
    (A : Finset G) (hA : 0 ∉ A) : |cost q₀ A 0| ≤ K := by
  have m : Matches (fun _ => A) (A : Set G) := by
    intro i; exact Eventually.of_forall (fun _ => Iff.rfl)
  have lim := (h (A : Set G) hA _ _ (fun _ => hA) (fun _ => hA) m m).add_const (cost q₀ A 0)
  simp only [sub_add_cancel, zero_add] at lim
  exact le_of_tendsto' lim.abs (fun n => b n A hA)

def shift (A : Finset G) (x : G) : Finset G :=
  A.image (fun y => -x + y)

omit [Countable G] in
theorem shift_view (A : Finset G) (x : G) :
    (shift A x : Set G) = view x A := by
  ext y
  simp only [mem_coe, shift, mem_image, view, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa using hz
  · intro h
    exact ⟨x+y, h, by simp⟩

omit [Countable G] in
theorem shift_zero {A : Finset G} {x : G} (hx : x ∉ A) : 0 ∉ shift A x := by
  intro hz
  have he : (0 : G) ∈ (shift A x : Set G) := hz
  rw [shift_view] at he
  exact hx (by simpa [view] using he)

omit [Countable G] in
theorem shift_cost {q₀ : Finset G → ℝ} (inv : Invariant q₀)
    (A : Finset G) (x : G) :
    cost q₀ (shift A x) 0 = cost q₀ A x := by
  unfold cost shift
  rw [inv A (-x)]
  have changeInsert := image_insert (fun y : G => -x+y) x A
  rw [neg_add_cancel] at changeInsert
  rw [← changeInsert, inv]

/-- A bounded sequential crossover extends at each local pattern
to a stable translation-invariant insertion rule. -/
def rule {q : ℕ → Finset G → ℝ} {q₀ : Finset G → ℝ}
    (h : Crossover q q₀) (inv : Invariant q₀)
    (K : ℝ) (k0 : 0 ≤ K) (b : ∀ n A, 0 ∉ A → |cost (q n) A 0| ≤ K) :
    LocalRule.Rule q₀ where
  γ := patternCost q₀
  K := K
  k0 := k0
  capped P := le_of_tendsto' (pattern_tendsto h P).abs
    (fun n => cap_target h b _ (approx_zero P n))
  finite A x hx := by
    rw [← shift_cost inv, ← shift_view]
    exact (pattern_finite h _ (shift_zero hx)).symm
  stable := pattern_stable h

#print axioms rule

end Lattice.InsertionLimit
