module

public import Lattice.ColdWalkSplit

@[expose] public section

noncomputable section
open scoped Classical BigOperators
open Continuum.BlockRotation

namespace Lattice.ColdWalk

variable {ι G : Type*} [AddCommGroup G]

def kernelTerm (c : G → ℂ) (b : Finset ι) (h : G) (z : b → G) : ℂ :=
  if (∑ i, z i) = h then mass c z else 0

def pathTerm (c : G → ℂ) (A : Finset G) (l : List (Finset ι)) (s : Finset ι)
    (x y : G) (z : s → G) : ℂ := if path A (extend s z) l x y then mass c z else 0

theorem summable_pathTerm_norm {c : G → ℂ} (hc : Summable (fun v ↦ ‖c v‖))
    (A : Finset G) (l : List (Finset ι)) (s : Finset ι) (x y : G) :
    Summable (fun z : s → G ↦ ‖pathTerm c A l s x y z‖) := by
  apply (summable_mass_norm hc).of_norm_bounded
  intro z
  unfold pathTerm
  split <;> simp [norm_nonneg]

/-- A block increment fixes the next site uniquely when it stays in A. -/
theorem pathTerm_cons (c : G → ℂ) (A : Finset G) (b : Finset ι) (l : List (Finset ι))
    (t : Finset ι) (disj : Disjoint b t) (ht : ∀ f ∈ l, f ⊆ t)
    (p : (b → G) × (t → G)) (x y : G) :
    (∑ j : A, kernelTerm c b (j.1 - x) p.1 * pathTerm c A l t j.1 y p.2) =
    pathTerm c A (b :: l) (b ∪ t) x y (join b t p) := by
  let h := ∑ i, p.1 i
  have he (j : A) : h = j.1 - x ↔ j.1 = x + h := by
    rw [eq_sub_iff_add_eq, add_comm h, eq_comm]
  have hp : path A (extend (b ∪ t) (join b t p)) l (x + h) y ↔
      path A (extend t p.2) l (x + h) y :=
    path_congr A _ _ l (fun f hf ↦ step_join_tail b t f disj (ht f hf) p) _ _
  unfold pathTerm
  rw [path, step_join_head, mass_join b t disj]
  change _ = @ite ℂ (x + h ∈ A ∧ path A (extend (b ∪ t) (join b t p)) l (x + h) y)
    (Classical.propDecidable _) (mass c p.1 * mass c p.2) 0
  rw [hp]
  by_cases ha : x + h ∈ A
  · let j₀ : A := ⟨x + h, ha⟩
    rw [Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ _) (fun j _ hj ↦ ?_)]
    · have hj : h = j₀.1 - x := (he j₀).mpr rfl
      unfold kernelTerm
      change (if h = j₀.1 - x then mass c p.1 else 0) *
        (if path A (extend t p.2) l (x + h) y then mass c p.2 else 0) = _
      rw [ite_eq_left hj]
      simp only [ha, true_and]
      split <;> simp
    · have hj' : ¬ h = j.1 - x := fun h ↦ hj (Subtype.ext ((he j).mp h))
      unfold kernelTerm
      change (if h = j.1 - x then mass c p.1 else 0) * _ = _
      simp [hj']
  · simp only [ha, false_and, ite_false]
    apply Finset.sum_eq_zero
    intro j _
    have hn : ¬ h = j.1 - x := fun q ↦ ha (((he j).mp q) ▸ j.2)
    unfold kernelTerm
    change (if h = j.1 - x then mass c p.1 else 0) * _ = _
    simp [hn]

/-- Ordered product of finite compressions of convolution powers. -/
def matrixProduct (c : G → ℂ) (A : Finset G) (l : List (Finset ι)) : Matrix A A ℂ :=
  (l.map fun b ↦ Crystal.compression (power c b.card) A).prod

theorem matrixProduct_entry {c : G → ℂ} (hc : Summable (fun v ↦ ‖c v‖))
    (A : Finset G) (l : List (Finset ι)) (s : Finset ι) (hd : l.Pairwise Disjoint)
    (hs : s = used l) (x y : A) :
    matrixProduct c A l x y = ∑' z : s → G, pathTerm c A l s x.1 y.1 z := by
  induction l generalizing s x y with
  | nil =>
    have hs' : s = ∅ := by simpa [used] using hs
    clear hs
    subst s
    let z₀ : (∅ : Finset ι) → G := fun _ ↦ 0
    rw [tsum_eq_single z₀]
    · rw [matrixProduct, List.map_nil, List.prod_nil, Matrix.one_apply, pathTerm, path]
      have hm : mass c z₀ = 1 := by
        unfold mass
        apply Finset.prod_eq_one
        intro i _
        exact (Finset.notMem_empty i.1 i.2).elim
      rw [hm]
      by_cases h : x = y
      · subst y
        simp only [ite_true]
      · have hn : x.1 ≠ y.1 := fun he ↦ h (Subtype.ext he)
        simp only [h, hn, ite_false]
    · intro z hz
      exfalso
      apply hz
      funext i
      exact (Finset.notMem_empty i.1 i.2).elim
  | cons b l ih =>
    let t := used l
    have hst : s = b ∪ t := hs.trans (used_cons b l)
    clear hs
    subst s
    obtain ⟨hb, hl⟩ := List.pairwise_cons.mp hd
    have disj : Disjoint b t := disjoint_used b l hb
    let e := splitEquiv (G := G) b t disj
    let f (j : A) (p : (b → G) × (t → G)) :=
      kernelTerm c b (j.1 - x.1) p.1 * pathTerm c A l t j.1 y.1 p.2
    have hf (j : A) : Summable (f j) := summable_mul_of_summable_norm
      (summable_kernel_summand_norm (ι := b) hc (j.1 - x.1))
      (summable_pathTerm_norm hc A l t j.1 y.1)
    calc
      matrixProduct c A (b :: l) x y = ∑ j : A, ∑' p : (b → G) × (t → G), f j p := by
        simp only [matrixProduct, List.map_cons, List.prod_cons, Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro j _
        change power c b.card (j.1 - x.1) * matrixProduct c A l j y = _
        rw [ih t hl rfl j y, ← show kernel b c (j.1 - x.1) = power c b.card (j.1 - x.1) by
          simpa using kernel_eq_power b c (j.1 - x.1)]
        exact tsum_mul_tsum_of_summable_norm (summable_kernel_summand_norm (ι := b) hc (j.1 - x.1))
          (summable_pathTerm_norm hc A l t j.1 y.1)
      _ = ∑' p : (b → G) × (t → G), ∑ j : A, f j p :=
        (Summable.tsum_finsetSum (fun j _ ↦ hf j)).symm
      _ = ∑' p : (b → G) × (t → G), pathTerm c A (b :: l) (b ∪ t) x.1 y.1 (e p) := by
        apply tsum_congr
        intro p
        exact pathTerm_cons c A b l t disj (fun f hf ↦ block_subset_used l f hf) p x.1 y.1
      _ = _ := e.tsum_eq _

end Lattice.ColdWalk
