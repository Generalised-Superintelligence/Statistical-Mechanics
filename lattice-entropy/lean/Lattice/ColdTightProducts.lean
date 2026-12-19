module

public import Lattice.ColdTightReplace

/-!
# Uniform replacement of bounded-length words

Products of every bounded length form one tight family. A common
window therefore controls each suffix in the product telescoping
identity, uniformly over the factors and over the two matrix indices.
-/

@[expose] public section
noncomputable section
open Set Filter Topology InnerProductSpace ContinuousLinearMap
open scoped Classical InnerProductSpace
namespace Lattice.ColdTight

open Lattice.LatticeFourier (Torus basis)

variable {d : Type*} [Fintype d]

def boundedProducts (F : Set (Op d)) (L : ℕ) : Set (Op d) := ⋃ n∈Finset.range (L+1), products F n

theorem tight_bounded_products {F : Set (Op d)} (hF : Tight F) (L : ℕ) : Tight (boundedProducts F L) :=
  tight_finset_union (Finset.range (L+1)) (products F) (fun n _ => tight_products hF n)

theorem list_mem_bounded_products (F : Set (Op d)) (L : ℕ) (l : List (Op d))
    (hl : l.length≤L) (h : ∀ A∈l, A∈F) : l.prod ∈ boundedProducts F L :=
  Set.mem_iUnion.mpr ⟨l.length,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hl),
    list_mem_products F l h⟩⟩

theorem list_difference_bound {F : Set (Op d)} (hF : Tight F) (L : ℕ) {R : Set (Pair d)}
    (hR : ∀ p∈R, p.1∈F ∧ p.2∈F) {δ : ℝ}
    (hc : ∀ p∈R, ∀ A∈boundedProducts F L, ∀ j : Index d, ‖(p.1-p.2) (A (basis d j))‖≤δ)
    (l : List (Pair d)) (hl : l.length≤L) (hm : ∀ p∈l, p∈R) (j : Index d) :
    ‖((l.map Prod.fst).prod-(l.map Prod.snd).prod) (basis d j)‖ ≤ (l.length:ℝ)*δ := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := hm p (by simp)
    have hlen : l.length≤L := (Nat.le_succ l.length).trans hl
    have hm' : ∀ q∈l, q∈R := fun q hq => hm q (by simp [hq])
    let U := (l.map Prod.fst).prod
    let V := (l.map Prod.snd).prod
    have hrest : V ∈ boundedProducts F L := by
      refine list_mem_bounded_products F L (l.map Prod.snd) (by simpa) ?_
      intro T hT
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hT
      exact (hR q (hm' q hq)).2
    have hdiff : ((p.1*U-p.2*V) (basis d j)) = p.1 ((U-V) (basis d j)) + (p.1-p.2) (V (basis d j)) := by
      simp only [sub_apply,mul_apply_eq_comp,map_sub]
      abel
    change ‖(p.1*U-p.2*V) (basis d j)‖ ≤ _
    rw [hdiff]
    refine (norm_add_le _ _).trans ?_
    have h₁ : ‖p.1 ((U-V) (basis d j))‖ ≤ (l.length:ℝ)*δ :=
      ((p.1.le_of_opNorm_le (hF.contraction p.1 (hR p hp).1) _).trans
        (by simpa only [one_mul] using ih hlen hm'))
    have h₂ := hc p hp V hrest j
    exact (add_le_add h₁ h₂).trans_eq (by simp only [List.length_cons,Nat.cast_succ]; ring)

theorem uniform_product_replace {F : Set (Op d)} (hF : Tight F) (L : ℕ)
    {R : ℕ → Set (Pair d)} (h : PairBasisLimit R) (hR : ∀ n, ∀ p∈R n, p.1∈F ∧ p.2∈F)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n in atTop, ∀ l : List (Pair d), l.length≤L → (∀ p∈l, p∈R n) → ∀ j : Index d,
      ‖((l.map Prod.fst).prod-(l.map Prod.snd).prod) (basis d j)‖≤ε := by
  let δ := ε/((L:ℝ)+1)
  have hδ : 0<δ := by positivity
  have hnorm : ∀ n, ∀ p∈R n, ‖p.1‖≤1 ∧ ‖p.2‖≤1 := fun n p hp =>
    ⟨hF.contraction p.1 (hR n p hp).1,hF.contraction p.2 (hR n p hp).2⟩
  filter_upwards [pair_uniform_on_tight h hnorm (tight_bounded_products hF L) δ hδ] with n hn l hl hm j
  refine (list_difference_bound hF L (hR n) hn l hl hm j).trans ?_
  have he : ((L:ℝ)+1)*δ = ε := by unfold δ; rw [mul_comm,div_mul_cancel₀ _ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (show (l.length:ℝ)≤(L:ℝ)+1 from by exact_mod_cast (Nat.le_succ_of_le hl)) hδ.le).trans_eq he

theorem uniform_product_entries {F : Set (Op d)} (hF : Tight F) (L : ℕ)
    {R : ℕ → Set (Pair d)} (h : PairBasisLimit R) (hR : ∀ n, ∀ p∈R n, p.1∈F ∧ p.2∈F)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n in atTop, ∀ l : List (Pair d), l.length≤L → (∀ p∈l, p∈R n) → ∀ i j : Index d,
      ‖⟪basis d i,((l.map Prod.fst).prod-(l.map Prod.snd).prod) (basis d j)⟫_ℂ‖≤ε := by
  filter_upwards [uniform_product_replace hF L h hR ε hε] with n hn l hl hm i j
  exact (norm_inner_le_norm _ _).trans (by simpa only [basis_norm,one_mul] using hn l hl hm j)

end Lattice.ColdTight
