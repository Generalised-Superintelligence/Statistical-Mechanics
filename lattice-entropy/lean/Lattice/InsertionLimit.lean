module

public import Lattice.LocalRule
public import Mathlib.Topology.Sequences

/-!
# Sequential criteria for a local insertion rule

Finite masks are tested for eventual agreement at each individual site. Compactness
of the countable product of two-point spaces turns this criterion into uniform
control of insertion costs and a rule on arbitrary patterns.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped Classical
open Lattice.SiteChange
namespace Lattice.InsertionLimit

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Countable G]

def Matches (A : ℕ → Finset G) (P : Set G) : Prop :=
  ∀ i, ∀ᶠ n in atTop, (i ∈ A n ↔ i ∈ P)

def Invariant (q : Finset G → ℝ) : Prop :=
  ∀ A x, q (A.image (fun y => x + y)) = q A

def Crossover (q : ℕ → Finset G → ℝ) (q₀ : Finset G → ℝ) : Prop :=
  ∀ (P : Set G), (0 : G) ∉ P → ∀ A B : ℕ → Finset G,
    (∀ n, 0 ∉ A n) → (∀ n, 0 ∉ B n) → Matches A P → Matches B P →
    Tendsto (fun n => cost (q n) (A n) 0 - cost q₀ (B n) 0) atTop (𝓝 0)

omit [Countable G] in
/-- Separate sequential limits with the same value imply crossover. -/
theorem crossover_of_limits {q : ℕ → Finset G → ℝ} {q₀ : Finset G → ℝ}
    (γ : Set G → ℝ)
    (h : ∀ (P : Set G), 0 ∉ P → ∀ A : ℕ → Finset G, (∀ n, 0 ∉ A n) →
      Matches A P → Tendsto (fun n => cost (q n) (A n) 0) atTop (𝓝 (γ P)))
    (h₀ : ∀ (P : Set G), 0 ∉ P → ∀ A : ℕ → Finset G, (∀ n, 0 ∉ A n) →
      Matches A P → Tendsto (fun n => cost q₀ (A n) 0) atTop (𝓝 (γ P))) :
    Crossover q q₀ := by
  intro P hP A B hA hB mA mB
  simpa only [sub_self] using (h P hP A hA mA).sub (h₀ P hP B hB mB)

variable (G) in
def exhaust : ℕ → Finset G :=
  fun n => (range n).preimage (Classical.choose (Countable.exists_injective_nat G))
    (Classical.choose_spec (Countable.exists_injective_nat G)).injOn

omit [AddCommGroup G] [DecidableEq G] in
theorem exhaust_eventually (i : G) : ∀ᶠ n in atTop, i ∈ exhaust G n := by
  apply eventually_atTop.mpr
  refine ⟨Classical.choose (Countable.exists_injective_nat G) i + 1, ?_⟩
  intro n hn
  simp only [exhaust, Finset.mem_preimage, Finset.mem_range]
  omega

def approx (P : Set G) (n : ℕ) : Finset G :=
  (exhaust G n).filter (fun i => i ∈ P ∧ i ≠ 0)

theorem approx_zero (P : Set G) (n : ℕ) : (0 : G) ∉ approx P n := by
  simp [approx]

theorem approx_matches {P : Set G} (h : 0 ∉ P) : Matches (approx P) P := by
  intro i
  filter_upwards [exhaust_eventually i] with n hn
  simp only [approx, mem_filter, hn, true_and]
  exact ⟨And.left, fun hi => ⟨hi, fun e => h (e ▸ hi)⟩⟩

theorem compact_masks (A : ℕ → Finset G) (hA : ∀ n, 0 ∉ A n) :
    ∃ (P : Set G) (φ : ℕ → ℕ), 0 ∉ P ∧ StrictMono φ ∧ Matches (A ∘ φ) P := by
  let B : ℕ → G → Bool := fun n i => decide (i ∈ A n)
  obtain ⟨b, _, φ, hφ, hb⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (G → Bool))).isSeqCompact
      (x := B) (fun _ => Set.mem_univ _)
  let P : Set G := {i | b i = true}
  have hm : Matches (A ∘ φ) P := by
    intro i
    have hi := (tendsto_pi_nhds.mp hb) i
    rw [nhds_discrete, tendsto_pure] at hi
    filter_upwards [hi] with n he
    change i ∈ A (φ n) ↔ b i = true
    change decide (i ∈ A (φ n)) = b i at he
    rw [← he]
    simp
  have hP : 0 ∉ P := by
    obtain ⟨n, hn⟩ := (hm 0).exists
    exact fun h => hA (φ n) (hn.mpr h)
  exact ⟨P, φ, hP, hφ, hm⟩

omit [Countable G] in
theorem crossover_target {q : ℕ → Finset G → ℝ} {q₀ : Finset G → ℝ}
    (h : Crossover q q₀) {P : Set G} (hP : 0 ∉ P) {A B : ℕ → Finset G}
    (hA : ∀ n, 0 ∉ A n) (hB : ∀ n, 0 ∉ B n)
    (mA : Matches A P) (mB : Matches B P) :
    Tendsto (fun n => cost q₀ (A n) 0 - cost q₀ (B n) 0) atTop (𝓝 0) := by
  have v := (h P hP A B hA hB mA mB).sub (h P hP A A hA hA mA mA)
  convert v using 1
  · ext n; ring
  · simp

theorem target_modulus {q : ℕ → Finset G → ℝ} {q₀ : Finset G → ℝ}
    (h : Crossover q q₀) (ε : ℝ) (e : 0 < ε) :
    ∃ N : Finset G, ∀ A B : Finset G, 0 ∉ A → 0 ∉ B →
      (∀ i ∈ N, i ∈ A ↔ i ∈ B) → |cost q₀ A 0 - cost q₀ B 0| ≤ ε := by
  by_contra hn
  push Not at hn
  choose A B hA hB agree bad using fun n => hn (exhaust G n)
  obtain ⟨P, φ, hP, hφ, hMA⟩ := compact_masks A hA
  have hMB : Matches (B ∘ φ) P := by
    intro i
    filter_upwards [hMA i, hφ.tendsto_atTop.eventually (exhaust_eventually i)] with n a b
    exact (agree (φ n) i b).symm.trans a
  have lim := (crossover_target h hP (fun n => hA (φ n)) (fun n => hB (φ n)) hMA hMB).abs
  have hl : ε ≤ |(0 : ℝ)| := ge_of_tendsto' lim (fun n => (bad (φ n)).le)
  have : ε ≤ 0 := by simpa using hl
  exact (not_lt_of_ge this) e

end Lattice.InsertionLimit
