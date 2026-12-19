module

public import Lattice.BadBumpsCover

/-!
# Extending disjoint sign sets under a fixed volume budget
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Topology
open scoped Classical
namespace Lattice.BadBumps

def budget (n : ℕ) : ℝ := (1/100)*(1-(1/2:ℝ)^n)
def spare (n : ℕ) : ℝ := (1/100)*(1/2:ℝ)^(n+2)

theorem spare_pos (n : ℕ) : 0 < spare n := by unfold spare; positivity

theorem budget_le (n : ℕ) : budget n ≤ 1/100 := by
  unfold budget
  have h : 0 ≤ (1/2:ℝ)^n := by positivity
  linarith

theorem budget_step (n : ℕ) : budget (n+1) = budget n+2*spare n := by
  unfold budget spare
  simp only [pow_succ]
  ring

structure State (n : ℕ) where
  forbidden : Set ℝ
  positive : Set ℝ
  negative : Set ℝ
  compact : IsCompact forbidden
  small : volume.real forbidden ≤ budget n
  pos_open : IsOpen positive
  neg_open : IsOpen negative
  pos_sub : positive ⊆ forbidden
  neg_sub : negative ⊆ forbidden
  disj : Disjoint positive negative

def initial : State 0 where
  forbidden := ∅
  positive := ∅
  negative := ∅
  compact := isCompact_empty
  small := by simp [budget]
  pos_open := isOpen_empty
  neg_open := isOpen_empty
  pos_sub := Subset.rfl
  neg_sub := Subset.rfl
  disj := by simp

theorem measure_small {n : ℕ} (s : State n) :
    volume s.forbidden ≤ ENNReal.ofReal (1/100:ℝ) := by
  rw [← ENNReal.ofReal_toReal s.compact.measure_lt_top.ne]
  exact ENNReal.ofReal_le_ofReal (s.small.trans (budget_le n))

/-- One extension may assign either sign at any finite collection of
previously unused points, provided the two collections are disjoint. -/
theorem add_centers {n : ℕ} (s : State n) (P Q : Finset ℝ)
    (p : ∀ x ∈ P, x∉s.forbidden) (q : ∀ x ∈ Q, x∉s.forbidden)
    (h : Disjoint P Q) :
    ∃ t : State (n+1), s.positive ⊆ t.positive ∧ s.negative ⊆ t.negative ∧
      (P:Set ℝ) ⊆ t.positive ∧ (Q:Set ℝ) ⊆ t.negative := by
  let U := (s.forbidden ∪ (Q:Set ℝ))ᶜ
  have o : IsOpen U := (s.compact.isClosed.union Q.finite_toSet.isClosed).isOpen_compl
  have pu : (P:Set ℝ) ⊆ U := by
    intro x hx
    change x∉s.forbidden ∪ (Q:Set ℝ)
    exact not_or.mpr ⟨p x hx,fun g => Finset.disjoint_left.mp h hx g⟩
  obtain ⟨A,K,a,b,c,d,e,f⟩ := finite_cover P o pu (spare_pos n)
  have avoidK (x : ℝ) (hx : x ∈ K) : x∉s.forbidden ∧ x∉Q := by
    have z := e hx
    change x ∉ s.forbidden ∪ (Q:Set ℝ) at z
    exact not_or.mp z
  let V := (s.forbidden ∪ K)ᶜ
  have v : IsOpen V := (s.compact.isClosed.union b.isClosed).isOpen_compl
  have qv : (Q:Set ℝ) ⊆ V := by
    intro x hx
    change x ∉ s.forbidden ∪ K
    exact not_or.mpr ⟨q x hx,fun g => (avoidK x g).2 hx⟩
  obtain ⟨B,J,i,j,k,l,m,w⟩ := finite_cover Q v qv (spare_pos n)
  have avoidJ (x : ℝ) (hx : x ∈ J) : x∉s.forbidden ∧ x∉K := by
    have z := m hx
    change x ∉ s.forbidden ∪ K at z
    exact not_or.mp z
  let t : State (n+1) := {
    forbidden := s.forbidden ∪ K ∪ J
    positive := s.positive ∪ A
    negative := s.negative ∪ B
    compact := (s.compact.union b).union j
    small := by
      calc
        _ ≤ volume.real (s.forbidden ∪ K)+volume.real J := measureReal_union_le _ _
        _ ≤ volume.real s.forbidden+volume.real K+volume.real J :=
          add_le_add (measureReal_union_le _ _) le_rfl
        _ ≤ budget n+spare n+spare n := add_le_add (add_le_add s.small f) w
        _ = _ := by rw [budget_step]; ring
    pos_open := s.pos_open.union a
    neg_open := s.neg_open.union i
    pos_sub := by
      intro x hx
      rcases hx with hx|hx
      · exact Or.inl (Or.inl (s.pos_sub hx))
      exact Or.inl (Or.inr (d hx))
    neg_sub := by
      intro x hx
      rcases hx with hx|hx
      · exact Or.inl (Or.inl (s.neg_sub hx))
      exact Or.inr (l hx)
    disj := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      rcases hx with hx|hx <;> rcases hy with hy|hy
      · exact Set.disjoint_left.mp s.disj hx hy
      · exact (avoidJ x (l hy)).1 (s.pos_sub hx)
      · exact (avoidK x (d hx)).1 (s.neg_sub hy)
      exact (avoidJ x (l hy)).2 (d hx) }
  exact ⟨t,subset_union_left,subset_union_left,c.trans subset_union_right,k.trans subset_union_right⟩

end Lattice.BadBumps
