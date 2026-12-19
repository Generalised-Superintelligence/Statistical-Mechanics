module

public import Lattice.ColdWalkEntry

@[expose] public section

noncomputable section
open scoped Classical BigOperators
open Continuum.BlockRotation

namespace Lattice.ColdWalk

variable {ι G : Type*} [AddCommGroup G]

/-- Number of starting sites of a closed forward walk which remains in A
at the block endpoints. -/
def count (A : Finset G) (z : ι → G) (l : List (Finset ι)) : ℕ :=
  (A.filter fun x ↦ path A z l x x).card

def traceTerm [Fintype ι] (c : G → ℂ) (A : Finset G) (l : List (Finset ι)) (z : ι → G) : ℂ :=
  mass c z * (count A z l : ℂ)

theorem norm_traceTerm_le [Fintype ι] (c : G → ℂ) (A : Finset G) (l : List (Finset ι)) (z : ι → G) :
    ‖traceTerm c A l z‖ ≤ ‖mass c z‖ * (A.card : ℝ) := by
  rw [traceTerm, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_filter_le A (fun x ↦ path A z l x x)) (norm_nonneg _)

theorem summable_traceTerm_norm [Fintype ι] {c : G → ℂ} (hc : Summable (fun v ↦ ‖c v‖))
    (A : Finset G) (l : List (Finset ι)) : Summable (fun z : ι → G ↦ ‖traceTerm c A l z‖) :=
  ((summable_mass_norm hc).mul_right (A.card : ℝ)).of_norm_bounded
    (fun z ↦ by simpa using norm_traceTerm_le c A l z)

def allEquiv [Fintype ι] : (ι → G) ≃ (↥(Finset.univ : Finset ι) → G) where
  toFun z i := z i.1
  invFun z i := z ⟨i, Finset.mem_univ i⟩
  left_inv _z := rfl
  right_inv _z := rfl

theorem extend_all [Fintype ι] (z : ι → G) : extend Finset.univ (allEquiv z) = z := by
  funext i
  rw [extend_mem _ _ _ (Finset.mem_univ i)]
  rfl

theorem mass_all [Fintype ι] (c : G → ℂ) (z : ι → G) : mass c (allEquiv z) = mass c z := by
  rw [mass_eq_prod_extend, extend_all]
  rfl

/-- Expansion of the finite trace into labelled walks with their exact
starting-site multiplicity. Hops are forward, since the (i,j) matrix
entry is the kernel at j-i. -/
theorem trace_expansion [Fintype ι] {c : G → ℂ} (hc : Summable (fun v ↦ ‖c v‖))
    (A : Finset G) (l : List (Finset ι)) (hl : l ∈ partitions Finset.univ) :
    Matrix.trace (matrixProduct c A l) = ∑' z : ι → G, traceTerm c A l z := by
  have hd := ((member Finset.univ l).mp hl).1
  have hs : (Finset.univ : Finset ι) = used l := ((Finset.mem_filter.mp hl).2).symm
  unfold Matrix.trace
  change (∑ x : A, matrixProduct c A l x x) = _
  simp_rw [fun x : A ↦ matrixProduct_entry hc A l Finset.univ hd hs x x]
  rw [← Summable.tsum_finsetSum (fun x _ ↦ (summable_pathTerm_norm hc A l Finset.univ x.1 x.1).of_norm)]
  rw [← (allEquiv (ι := ι) (G := G)).tsum_eq]
  apply tsum_congr
  intro z
  simp only [pathTerm, extend_all, mass_all]
  rw [Finset.sum_coe_sort A (fun x ↦ if path A z l x x then mass c z else 0), ← Finset.sum_filter]
  simp [traceTerm, count, nsmul_eq_mul, mul_comm]

/-- The combined displacement of disjoint successive blocks is the
displacement of all the labels they cover. -/
theorem total_used (z : ι → G) (l : List (Finset ι)) (hd : l.Pairwise Disjoint) :
    (l.map (step z)).sum = step z (used l) := by
  induction l with
  | nil => simp [step, used]
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.pairwise_cons.mp hd
    rw [List.map_cons, List.sum_cons, ih hl, used_cons]
    simp only [step, Finset.sum_union (disjoint_used b l hb)]

theorem path_total (A : Finset G) (z : ι → G) (l : List (Finset ι)) (x y : G)
    (h : path A z l x y) : y = x + (l.map (step z)).sum := by
  induction l generalizing x with
  | nil => simpa [path] using h.symm
  | cons b l ih =>
    obtain ⟨_, ht⟩ := h
    rw [List.map_cons, List.sum_cons, ← add_assoc]
    exact ih (x + step z b) ht

theorem path_closed [Fintype ι] (A : Finset G) (z : ι → G) (l : List (Finset ι))
    (hl : l ∈ partitions Finset.univ) (x : G) (h : path A z l x x) : ∑ i, z i = 0 := by
  have hd := ((member Finset.univ l).mp hl).1
  have hs : used l = (Finset.univ : Finset ι) := (Finset.mem_filter.mp hl).2
  have ht := path_total A z l x x h
  rw [total_used z l hd, hs, step] at ht
  exact add_left_cancel (show x + (∑ i, z i) = x + 0 by simpa using ht.symm)

theorem count_zero_of_not_closed [Fintype ι] (A : Finset G) (z : ι → G) (l : List (Finset ι))
    (hl : l ∈ partitions Finset.univ) (hz : (∑ i, z i) ≠ 0) : count A z l = 0 := by
  unfold count
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact hz (path_closed A z l hl x (Finset.mem_filter.mp hx).2)

/-- The trace only contains increments of zero total displacement. -/
theorem trace_expansion_closed [Fintype ι] {c : G → ℂ} (hc : Summable (fun v ↦ ‖c v‖))
    (A : Finset G) (l : List (Finset ι)) (hl : l ∈ partitions Finset.univ) :
    Matrix.trace (matrixProduct c A l) = ∑' z : ι → G,
      if (∑ i, z i) = 0 then traceTerm c A l z else 0 := by
  rw [trace_expansion hc A l hl]
  apply tsum_congr
  intro z
  by_cases hz : (∑ i, z i) = 0
  · simp [hz]
  · simp [hz, traceTerm, count_zero_of_not_closed A z l hl hz]

theorem summable_closed_traceTerm_norm [Fintype ι] {c : G → ℂ} (hc : Summable (fun v ↦ ‖c v‖))
    (A : Finset G) (l : List (Finset ι)) :
    Summable (fun z : ι → G ↦ ‖if (∑ i, z i) = 0 then traceTerm c A l z else 0‖) := by
  apply (summable_traceTerm_norm hc A l).of_norm_bounded
  intro z
  split <;> simp [norm_nonneg]

end Lattice.ColdWalk
