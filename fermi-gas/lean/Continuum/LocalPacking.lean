module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Finite nets with a scale-independent overlap bound
-/

@[expose] public section
noncomputable section
open Set Metric
open scoped Classical
namespace Continuum.LocalPacking

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set E} {L : ℝ} {S : Finset E}

def Apart (L : ℝ) (S : Finset E) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → L < dist x y

theorem bound (h : Bornology.IsBounded U) (p : 0 < L) :
    ∃ n : ℕ, ∀ (S : Finset E) (f : E → E), (∀ x ∈ S, f x ∈ U) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → L < dist (f x) (f y)) → S.card ≤ n := by
  obtain ⟨V,_,q,w⟩ := h.isCompact_closure.finite_cover_balls (half_pos p)
  refine ⟨q.toFinset.card,fun S f i j => ?_⟩
  have a : ∀ x ∈ S, ∃ y ∈ V, dist (f x) y < L/2 := by
    intro x o
    simpa only [mem_iUnion,exists_prop,mem_ball] using w (subset_closure (i x o))
  choose! c hc hd using a
  refine Finset.card_le_card_of_injOn c (fun x k => q.mem_toFinset.mpr (hc x k)) ?_
  intro x hx y hy e
  by_contra d
  have t := j x hx y hy d
  have k := hd x hx
  rw [e] at k
  linarith [dist_triangle_right (f x) (f y) (c y),hd y hy]

theorem net (h : Bornology.IsBounded U) (p : 0 < L) :
    ∃ S : Finset E, Apart L S ∧ ∀ y ∈ U, ∃ x ∈ S, dist y x ≤ L := by
  obtain ⟨n,w⟩ := bound h p
  let P (j : ℕ) := ∃ S : Finset E, (∀ x ∈ S, x ∈ U) ∧ Apart L S ∧ S.card = j
  have zero : P 0 := ⟨∅,by simp,by simp [Apart],rfl⟩
  obtain ⟨S,u,a,e⟩ := Nat.findGreatest_spec (Nat.zero_le n) zero
  refine ⟨S,a,?_⟩
  intro y v
  by_contra! r
  have o : y ∉ S := fun i => by simpa [not_lt_of_ge p.le] using r y i
  have k : Apart L (insert y S) := by
    intro i l j m t
    rcases Finset.mem_insert.mp l with rfl|hl <;> rcases Finset.mem_insert.mp m with rfl|hm
    · exact (t rfl).elim
    · exact r j hm
    · rw [dist_comm]; exact r i hl
    · exact a _ hl _ hm t
  have b : ∀ x ∈ insert y S, x ∈ U := by
    intro x l
    rcases Finset.mem_insert.mp l with rfl|l
    · exact v
    exact u _ l
  have j := Nat.le_findGreatest (P := P) (w _ id b k) ⟨_,b,k,rfl⟩
  rw [Finset.card_insert_of_notMem o,e] at j
  exact Nat.not_succ_le_self _ j

theorem overlap (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ n : ℕ, ∀ {L : ℝ} {S : Finset E}, 0 < L → Apart L S →
      ∀ a, (S.filter (fun x => dist a x ≤ 3*L)).card ≤ n := by
  obtain ⟨n,w⟩ := bound (isBounded_closedBall (x := (0:E)) (r := 3)) zero_lt_one
  refine ⟨n,fun {L S} p h a => w _ (fun x => L⁻¹ • (x-a)) ?_ ?_⟩
  · intro x t
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ p,← dist_eq_norm,dist_comm,mul_comm]
    exact (Finset.mem_filter.mp t).2
  intro x t y u e
  rw [dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
    Real.norm_of_nonneg (by positivity),lt_inv_mul_iff₀ p,mul_one,← dist_eq_norm]
  exact h _ (Finset.mem_filter.mp t).1 _ (Finset.mem_filter.mp u).1 e

end Continuum.LocalPacking
