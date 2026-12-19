module

public import Lattice.OuterTraceLimit

/-!
# Exterior and symmetric insertion rules

The exterior rule is the negative of the original rule on the complementary
pattern with its central site removed. Both rules retain the same bound
and continuity modulus. Their arithmetic mean describes the symmetric
trace response.
-/

@[expose] public section
noncomputable section
open Finset Set Filter Topology
open scoped Classical
open Lattice.SiteChange Lattice.LocalRule
namespace Lattice.OuterTrace

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Countable G]
variable {q q' : Finset G → ℝ}

def reversePattern (P : Set G) : Set G := {t | t ≠ 0 ∧ t ∉ P}

omit [Countable G] in
theorem reverse_view (S : Finset G) (x : G) :
    reversePattern (view x S) = {t | x+t ∉ insert x S} := by
  ext t
  simp only [reversePattern,view,Set.mem_ofPred_eq,Finset.mem_insert,not_or]
  constructor
  · intro h
    refine ⟨fun e => h.1 (add_left_cancel (e.trans (add_zero x).symm)),h.2⟩
  · intro h
    exact ⟨fun e => h.1 (by simp [e]),h.2⟩

omit [Countable G] [DecidableEq G] in
private theorem reverse_agree {N : Finset G} {P Q : Set G}
    (h : ∀ t ∈ N, t ∈ P ↔ t ∈ Q) :
    ∀ t ∈ N, t ∈ reversePattern P ↔ t ∈ reversePattern Q := by
  intro t ht
  simp only [reversePattern,Set.mem_ofPred_eq,h t ht]

/-- The stable exterior rule has the original uniform cost bound. -/
def outer_rule (r : Rule q) : Rule (outer r) where
  γ P := -r.γ (reversePattern P)
  K := r.K
  k0 := r.k0
  capped P := by rw [abs_neg]; exact r.capped _
  finite A x hx := by rw [cost_outer r A x hx,reverse_view]
  stable ε p := by
    obtain ⟨N,hN⟩ := r.stable ε p
    refine ⟨N,fun P Q h => ?_⟩
    rw [show -r.γ (reversePattern P) - -r.γ (reversePattern Q) =
      -(r.γ (reversePattern P)-r.γ (reversePattern Q)) by ring,abs_neg]
    exact hN _ _ (reverse_agree h)

def qM (r : Rule q) (S : Finset G) : ℝ := (q S+outer r S)/2

theorem qM_empty (r : Rule q) (h : q ∅ = 0) : qM r ∅ = 0 := by simp [qM,h]

/-- This is the limit of half the finite mutual-information trace, for
every exhaustion of the ambient lattice. -/
theorem qM_tendsto (r : Rule q) {U : ℕ → Finset G} (hU : Exhausts U)
    (S : Finset G) :
    Tendsto (fun n => (q S+q (U n \ S)-q (U n))/2) atTop (𝓝 (qM r S)) := by
  simpa only [qM,add_sub_assoc] using
    ((tendsto_const_nhds.add (outer_tendsto r hU S)).div_const 2)

theorem cost_qM (r : Rule q) (S : Finset G) (x : G) :
    cost (qM r) S x = (cost q S x+cost (outer r) S x)/2 := by
  unfold cost qM
  ring

/-- Averaging the interior and exterior rules preserves the cost bound
and continuity modulus. -/
def qM_rule (r : Rule q) : Rule (qM r) where
  γ P := (r.γ P-r.γ (reversePattern P))/2
  K := r.K
  k0 := r.k0
  capped P := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num)]
    exact (abs_sub _ _).trans (by linarith only [r.capped P,r.capped (reversePattern P)])
  finite A x hx := by
    rw [cost_qM,r.finite A x hx,cost_outer r A x hx,reverse_view]
    ring
  stable ε p := by
    obtain ⟨N,hN⟩ := r.stable ε p
    refine ⟨N,fun P Q h => ?_⟩
    have e := hN P Q h
    have f := hN (reversePattern P) (reversePattern Q) (reverse_agree h)
    rw [show (r.γ P-r.γ (reversePattern P))/2 -
        (r.γ Q-r.γ (reversePattern Q))/2 =
      ((r.γ P-r.γ Q)-(r.γ (reversePattern P)-r.γ (reversePattern Q)))/2 by ring,
      abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num)]
    exact (abs_sub _ _).trans (by linarith only [e,f])

theorem outer_cost_bound (r : Rule q) {S : Finset G} {x : G} (hx : x ∉ S) :
    |cost (outer r) S x| ≤ r.K :=
  (outer_rule r).bounded hx

theorem qM_cost_bound (r : Rule q) {S : Finset G} {x : G} (hx : x ∉ S) :
    |cost (qM r) S x| ≤ r.K :=
  (qM_rule r).bounded hx

/-- Uniform convergence for finite insertion costs extends to the exterior
cost at the same quantitative tolerance. -/
theorem exterior_difference (r : Rule q) (r' : Rule q') {M : ℝ}
    (h : ∀ S x, x ∉ S → |cost q S x-cost q' S x| ≤ M)
    (S : Finset G) (x : G) (hx : x ∉ S) :
    |cost (outer r) S x-cost (outer r') S x| ≤ M := by
  let P : Set G := {t | x+t ∉ insert x S}
  have p : (0:G) ∉ P := by simp [P]
  have e := gamma_difference r r' h p
  rw [cost_outer r S x hx,cost_outer r' S x hx]
  change |-r.γ P - -r'.γ P| ≤ M
  rw [show -r.γ P - -r'.γ P = -(r.γ P-r'.γ P) by ring,abs_neg]
  exact e

theorem symmetric_difference (r : Rule q) (r' : Rule q') {M : ℝ}
    (h : ∀ S x, x ∉ S → |cost q S x-cost q' S x| ≤ M)
    (S : Finset G) (x : G) (hx : x ∉ S) :
    |cost (qM r) S x-cost (qM r') S x| ≤ M := by
  have a := h S x hx
  have b := exterior_difference r r' h S x hx
  rw [cost_qM,cost_qM,show
    (cost q S x+cost (outer r) S x)/2 - (cost q' S x+cost (outer r') S x)/2 =
    ((cost q S x-cost q' S x)+(cost (outer r) S x-cost (outer r') S x))/2 by ring,
    abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num)]
  exact (abs_add_le _ _).trans (by linarith only [a,b])

variable {ι : Type*} {l : Filter ι}
variable {Q : ι → Finset G → ℝ} {q₀ : Finset G → ℝ}

theorem outer_uniform (r : ∀ n, Rule (Q n)) (r₀ : Rule q₀)
    (lim : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l,
      ∀ S x, x ∉ S → |cost (Q n) S x-cost q₀ S x| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l,
      ∀ S x, x ∉ S → |cost (outer (r n)) S x - cost (outer r₀) S x| ≤ ε := by
  intro ε p
  filter_upwards [lim ε p] with n hn
  exact exterior_difference (r n) r₀ hn

theorem qM_uniform (r : ∀ n, Rule (Q n)) (r₀ : Rule q₀)
    (lim : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l,
      ∀ S x, x ∉ S → |cost (Q n) S x-cost q₀ S x| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l,
      ∀ S x, x ∉ S → |cost (qM (r n)) S x - cost (qM r₀) S x| ≤ ε := by
  intro ε p
  filter_upwards [lim ε p] with n hn
  exact symmetric_difference (r n) r₀ hn

#print axioms qM_tendsto
#print axioms outer_rule
#print axioms qM_rule
#print axioms exterior_difference
#print axioms qM_uniform

end Lattice.OuterTrace
