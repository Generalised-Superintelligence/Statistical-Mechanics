module

public import Lattice.BadBumpsCenters
public import Lattice.BadGrid

/-!
# A bounded smooth function with arbitrarily large alternating grid patterns
-/

@[expose] public section
noncomputable section
open Set
open scoped Classical ContDiff
namespace Lattice.BadBumps

structure Transition {n : ℕ} (s : State n) where
  next : State (n+1)
  pos_mono : s.positive ⊆ next.positive
  neg_mono : s.negative ⊆ next.negative
  pattern : ∃ M : ℕ, n < M ∧ ∃ θ : ℝ, ∃ S : Finset ℤ, M ≤ 10*S.card ∧
    (∀ i ∈ S, ∀ j : ℕ, j ≤ 2 → gridPoint M θ i j ∈ Ioo 0 1 ∧
      (if j=1 then gridPoint M θ i j ∈ next.negative else gridPoint M θ i j ∈ next.positive))

theorem transition_exists {n : ℕ} (s : State n) : Nonempty (Transition s) := by
  obtain ⟨M,hm,θ,S,hs,pts,sep⟩ := BadGrid.free_grid s.forbidden
    s.compact.measurableSet (measure_small s) n
  have p : 0 < M := (Nat.zero_le n).trans_lt hm
  obtain ⟨t,a,b,c⟩ := add_grid s p θ S pts sep
  exact ⟨⟨t,a,b,⟨M,hm,θ,S,hs,c⟩⟩⟩

def advance {n : ℕ} (s : State n) : Transition s :=
  Classical.choice (transition_exists s)

def run : (n : ℕ) → State n
  | 0 => initial
  | n+1 => (advance (run n)).next

theorem positive_mono : Monotone (fun n : ℕ => (run n).positive) :=
  monotone_nat_of_le_succ (fun n => (advance (run n)).pos_mono)

theorem negative_mono : Monotone (fun n : ℕ => (run n).negative) :=
  monotone_nat_of_le_succ (fun n => (advance (run n)).neg_mono)

def positiveSet : Set ℝ := ⋃ n : ℕ, (run n).positive

def negativeSet : Set ℝ := ⋃ n : ℕ, (run n).negative

theorem sign_sets_disjoint : Disjoint positiveSet negativeSet := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨n,a⟩ := mem_iUnion.mp hx
  obtain ⟨m,b⟩ := mem_iUnion.mp hy
  exact Set.disjoint_left.mp (run (max n m)).disj
    (positive_mono (le_max_left _ _) a) (negative_mono (le_max_right _ _) b)

/-- Arbitrarily fine shifted grids contain a positive fraction of
disjoint positive-negative-positive triples for one bounded smooth
function. No lower bound on the amplitudes is required. -/
theorem exists_bad_bumps :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, |f x| ≤ 1/4) ∧
      ∀ K : ℕ, ∃ M : ℕ, K < M ∧ ∃ θ : ℝ, ∃ S : Finset ℤ,
        M ≤ 10*S.card ∧ ∀ i ∈ S, ∀ j : ℕ, j ≤ 2 →
          let x := ((i:ℝ)+j+θ)/M
          x ∈ Ioo 0 1 ∧ (if j=1 then f x < 0 else 0 < f x) := by
  have p : IsOpen positiveSet := isOpen_iUnion (fun n => (run n).pos_open)
  have q : IsOpen negativeSet := isOpen_iUnion (fun n => (run n).neg_open)
  obtain ⟨f,fc,fb,fp,fn⟩ := smooth_signs p q sign_sets_disjoint
  refine ⟨f,fc,fb,?_⟩
  intro K
  obtain ⟨M,hm,θ,S,hs,pts⟩ := (advance (run K)).pattern
  refine ⟨M,hm,θ,S,hs,?_⟩
  intro i hi j hj
  have h := pts i hi j hj
  change gridPoint M θ i j ∈ Ioo 0 1 ∧
    (if j=1 then f (gridPoint M θ i j)<0 else 0<f (gridPoint M θ i j))
  refine ⟨h.1,?_⟩
  by_cases e : j=1
  · rw [ite_eq_left e]
    apply fn
    refine mem_iUnion.mpr ⟨K+1,?_⟩
    simpa only [run,e,ite_true] using h.2
  rw [ite_eq_right e]
  apply fp
  refine mem_iUnion.mpr ⟨K+1,?_⟩
  simpa only [run,ite_eq_right e] using h.2

end Lattice.BadBumps
