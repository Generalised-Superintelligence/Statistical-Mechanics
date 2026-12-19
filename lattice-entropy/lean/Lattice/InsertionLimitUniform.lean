module

public import Lattice.InsertionLimitRule

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped Classical
open Lattice.SiteChange Lattice.LocalRule
namespace Lattice.InsertionLimit

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Countable G]

/-- A convergent sequence of finite masks can be extended to missing
indices of an increasing subsequence while retaining its limiting pattern. -/
theorem extend_masks {P : Set G} (hP : 0 ∉ P) {U : ℕ → Finset G}
    (hU : ∀ n, 0 ∉ U n) (mU : Matches U P)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ F : ℕ → Finset G, (∀ n, 0 ∉ F n) ∧ Matches F P ∧ ∀ n, F (φ n) = U n := by
  let F := fun n => if h : ∃ j, φ j = n then U h.choose else approx P n
  refine ⟨F, ?_, ?_, ?_⟩
  · intro n
    simp only [F]
    split
    · exact hU _
    · exact approx_zero _ _
  · intro i
    obtain ⟨N, hN⟩ := eventually_atTop.mp (mU i)
    obtain ⟨M, hM⟩ := eventually_atTop.mp (approx_matches hP i)
    refine eventually_atTop.mpr ⟨max (φ N) M, ?_⟩
    intro n hn
    simp only [F]
    split
    · rename_i he
      apply hN
      apply hφ.le_iff_le.mp
      rw [he.choose_spec]
      exact (le_max_left _ _).trans hn
    · exact hM n ((le_max_right _ _).trans hn)
  · intro n
    have he : ∃ j, φ j = φ n := ⟨n, rfl⟩
    rw [show F (φ n) = U he.choose by simp [F, he]]
    rw [hφ.injective he.choose_spec]

theorem crossover_subseq {q : ℕ → Finset G → ℝ} {q₀ : Finset G → ℝ}
    (h : Crossover q q₀) {P : Set G} (hP : 0 ∉ P)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {A B : ℕ → Finset G}
    (hA : ∀ n, 0 ∉ A n) (hB : ∀ n, 0 ∉ B n)
    (mA : Matches A P) (mB : Matches B P) :
    Tendsto (fun n => cost (q (φ n)) (A n) 0 - cost q₀ (B n) 0) atTop (𝓝 0) := by
  obtain ⟨F, hF, mF, eqF⟩ := extend_masks hP hA mA hφ
  obtain ⟨J, hJ, mJ, eqJ⟩ := extend_masks hP hB mB hφ
  have lim := (h P hP F J hF hJ mF mJ).comp hφ.tendsto_atTop
  simpa [Function.comp_def, eqF, eqJ] using lim

theorem uniform_origin {q : ℕ → Finset G → ℝ} {q₀ : Finset G → ℝ}
    (h : Crossover q q₀) (ε : ℝ) (e : 0 < ε) :
    ∀ᶠ n in atTop, ∀ A : Finset G, 0 ∉ A →
      |cost (q n) A 0 - cost q₀ A 0| ≤ ε := by
  by_contra he
  have he' : ∃ᶠ n in atTop, ¬ (∀ A : Finset G, 0 ∉ A →
      |cost (q n) A 0 - cost q₀ A 0| ≤ ε) := by
    simpa only [Filter.Frequently, not_not] using he
  have bad : ∃ᶠ n in atTop, ∃ A : Finset G, 0 ∉ A ∧
      ε < |cost (q n) A 0 - cost q₀ A 0| := by
    apply he'.mono
    intro n hn
    push Not at hn
    exact hn
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop bad
  choose A hA hbad using hbad
  obtain ⟨P, ψ, hP, hψ, mA⟩ := compact_masks A hA
  have lim := crossover_subseq h hP (hφ.comp hψ)
    (fun n => hA (ψ n)) (fun n => hA (ψ n)) mA mA
  have z : ε ≤ |(0 : ℝ)| := ge_of_tendsto' lim.abs (fun n => (hbad (ψ n)).le)
  have z' : ε ≤ 0 := by simpa using z
  exact (not_lt_of_ge z') e

/-- Uniform convergence of insertion costs, with no dependence on the
number of occupied sites or the location of the insertion. -/
theorem uniform {q : ℕ → Finset G → ℝ} {q₀ : Finset G → ℝ}
    (h : Crossover q q₀) (inv : ∀ n, Invariant (q n)) (inv₀ : Invariant q₀)
    (ε : ℝ) (e : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (A : Finset G) (x : G), x ∉ A →
      |cost (q n) A x - cost q₀ A x| ≤ ε := by
  filter_upwards [uniform_origin h ε e] with n hn
  intro A x hx
  rw [← shift_cost (inv n) A x, ← shift_cost inv₀ A x]
  exact hn (shift A x) (shift_zero hx)

#print axioms uniform

end Lattice.InsertionLimit
