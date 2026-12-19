module

public import Lattice.ColdTightProducts
public import Lattice.ColdTelescope

/-!
# Uniform replacement of the cyclic trace contexts

Each cyclic context is an ordered word of multipliers and frames.
The paired list records the same frame at each occurrence and the
approximating and limiting multiplier at each symbol occurrence.
-/

@[expose] public section
noncomputable section
open Set Filter Topology InnerProductSpace ContinuousLinearMap
open scoped Classical InnerProductSpace
namespace Lattice.ColdTight

open Lattice.LatticeFourier (Torus basis)
open Lattice.ColdTelescope (word cyclicContexts cyclicContexts_get)

variable {d : Type*} [Fintype d]

def wordPairs (M : ℕ → Op d) (P A : Op d) (l : List ℕ) : List (Pair d) :=
  l.flatMap (fun k => [(M k,P),(A,A)])

theorem wordPairs_fst (M : ℕ → Op d) (P A : Op d) (l : List ℕ) :
    ((wordPairs M P A l).map Prod.fst).prod = word M A l := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    simp only [wordPairs,List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,List.prod_cons,
      ColdTelescope.word_cons,mul_assoc]
    rw [← wordPairs,ih]

theorem wordPairs_snd (M : ℕ → Op d) (P A : Op d) (l : List ℕ) :
    ((wordPairs M P A l).map Prod.snd).prod = word (fun _ : ℕ => P) A l := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    simp only [wordPairs,List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,List.prod_cons,
      ColdTelescope.word_cons,mul_assoc]
    rw [← wordPairs,ih]

theorem wordPairs_length (M : ℕ → Op d) (P A : Op d) (l : List ℕ) :
    (wordPairs M P A l).length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    simp only [wordPairs,List.flatMap_cons,List.cons_append,List.nil_append,List.length_cons]
    rw [← wordPairs,ih]
    omega

def contextPairs (M : ℕ → Op d) (P A B : Op d) (l : List ℕ) (j : ℕ) (hj : j<l.length) : List (Pair d) :=
  wordPairs M P B (l.drop (j+1)) ++ wordPairs M P A (l.take j) ++ [(M l[j],P)]

theorem contextPairs_fst (M : ℕ → Op d) (P A B : Op d) (l : List ℕ) (j : ℕ) (hj : j<l.length) :
    ((contextPairs M P A B l j hj).map Prod.fst).prod =
      (cyclicContexts M A B l)[j]'(by rwa [ColdTelescope.cyclicContexts_length]) := by
  rw [cyclicContexts_get M A B l j hj]
  simp [contextPairs,List.map_append,List.prod_append,wordPairs_fst,mul_assoc]

theorem contextPairs_snd (M : ℕ → Op d) (P A B : Op d) (l : List ℕ) (j : ℕ) (hj : j<l.length) :
    ((contextPairs M P A B l j hj).map Prod.snd).prod =
      (cyclicContexts (fun _ : ℕ => P) A B l)[j]'(by rwa [ColdTelescope.cyclicContexts_length]) := by
  rw [cyclicContexts_get (fun _ : ℕ => P) A B l j hj]
  simp [contextPairs,List.map_append,List.prod_append,wordPairs_snd,mul_assoc]

theorem contextPairs_length_le (M : ℕ → Op d) (P A B : Op d) (l : List ℕ) (j : ℕ) (hj : j<l.length) :
    (contextPairs M P A B l j hj).length ≤ 4*l.length+1 := by
  simp only [contextPairs,List.length_append,List.length_cons,List.length_nil,wordPairs_length,
    List.length_drop,List.length_take]
  omega

def contextFamily (F : Set (Op d)) (M : ℕ → ℕ → Op d) (P : Op d) (l : List ℕ) : Set (Op d) :=
  F ∪ ⋃ k∈l.toFinset, (Set.range (fun n => M n k) ∪ {P})

def contextRelation (F : Set (Op d)) (M : ℕ → ℕ → Op d) (P : Op d) (l : List ℕ) (n : ℕ) : Set (Pair d) :=
  {p | p.1=p.2 ∧ p.1∈F} ∪ ⋃ k∈l.toFinset, {(M n k,P)}

theorem contextFamily_tight (F : Set (Op d)) (hF : Tight F) (M : ℕ → ℕ → Op d) (P : Op d) (l : List ℕ)
    (hM : ∀ k∈l, Tight (Set.range (fun n => M n k) ∪ {P})) : Tight (contextFamily F M P l) := by
  exact tight_union hF (tight_finset_union l.toFinset (fun k => Set.range (fun n => M n k) ∪ {P})
    (fun k hk => hM k (List.mem_toFinset.mp hk)))

theorem contextRelation_limit (F : Set (Op d)) (M : ℕ → ℕ → Op d) (P : Op d) (l : List ℕ)
    (hM : ∀ k∈l, UniformBasisLimit (fun n => M n k) P) : PairBasisLimit (contextRelation F M P l) := by
  exact pair_limit_union (pair_limit_fixed F) (pair_limit_finset_union l.toFinset
    (fun k n => {(M n k,P)}) (fun k hk => pair_limit_single (hM k (List.mem_toFinset.mp hk))))

theorem contextRelation_mem (F : Set (Op d)) (M : ℕ → ℕ → Op d) (P : Op d) (l : List ℕ)
    (n : ℕ) (p : Pair d) (hp : p∈contextRelation F M P l n) :
    p.1∈contextFamily F M P l ∧ p.2∈contextFamily F M P l := by
  rcases hp with hp|hp
  · exact ⟨Or.inl hp.2,Or.inl (hp.1 ▸ hp.2)⟩
  · obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hp
    obtain ⟨hk',hp'⟩ := Set.mem_iUnion.mp hk
    have hp'' : p=(M n k,P) := hp'
    rw [hp'']
    exact ⟨Or.inr (Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨hk',Or.inl ⟨n,rfl⟩⟩⟩),
      Or.inr (Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨hk',Or.inr (by simp)⟩⟩)⟩

theorem wordPairs_mem (F : Set (Op d)) (M : ℕ → ℕ → Op d) (P A : Op d) (hA : A∈F)
    (l w : List ℕ) (hw : ∀ k∈w, k∈l) (n : ℕ) :
    ∀ p∈wordPairs (M n) P A w, p∈contextRelation F M P l n := by
  intro p hp
  obtain ⟨k,hk,hp'⟩ := List.mem_flatMap.mp hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp'
  rcases hp' with h|h
  · rw [h]
    exact Or.inr (Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨List.mem_toFinset.mpr (hw k hk),by simp⟩⟩)
  · rw [h]
    exact Or.inl ⟨rfl,hA⟩

theorem contextPairs_mem (F : Set (Op d)) (M : ℕ → ℕ → Op d) (P A B : Op d) (hA : A∈F) (hB : B∈F)
    (l : List ℕ) (j : ℕ) (hj : j<l.length) (n : ℕ) :
    ∀ p∈contextPairs (M n) P A B l j hj, p∈contextRelation F M P l n := by
  intro p hp
  simp only [contextPairs,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with (hp|hp)|hp
  · exact wordPairs_mem F M P B hB l (l.drop (j+1)) (fun _ h => List.mem_of_mem_drop h) n p hp
  · exact wordPairs_mem F M P A hA l (l.take j) (fun _ h => List.mem_of_mem_take h) n p hp
  · rw [hp]
    exact Or.inr (Set.mem_iUnion.mpr ⟨l[j],Set.mem_iUnion.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _),by simp⟩⟩)

theorem cyclic_context_replacement (F : Set (Op d)) (hF : Tight F) (M : ℕ → ℕ → Op d) (P : Op d) (l : List ℕ)
    (hM : ∀ k∈l, Tight (Set.range (fun n => M n k) ∪ {P}))
    (hL : ∀ k∈l, UniformBasisLimit (fun n => M n k) P) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n in atTop, ∀ A∈F, ∀ B∈F, ∀ j : ℕ, ∀ hj : j<l.length, ∀ x y : Index d,
      ‖⟪basis d y,((cyclicContexts (M n) A B l)[j]'(by rwa [ColdTelescope.cyclicContexts_length]) -
        (cyclicContexts (fun _ : ℕ => P) A B l)[j]'(by rwa [ColdTelescope.cyclicContexts_length])) (basis d x)⟫_ℂ‖≤ε := by
  have hU := contextFamily_tight F hF M P l hM
  have hR := contextRelation_limit F M P l hL
  have hmem := contextRelation_mem F M P l
  filter_upwards [uniform_product_entries hU (4*l.length+1) hR hmem ε hε] with n hn A hA B hB j hj x y
  have h := hn (contextPairs (M n) P A B l j hj) (contextPairs_length_le _ _ _ _ _ _ _)
    (contextPairs_mem F M P A B hA hB l j hj n) y x
  rw [contextPairs_fst,contextPairs_snd] at h
  exact h

end Lattice.ColdTight
