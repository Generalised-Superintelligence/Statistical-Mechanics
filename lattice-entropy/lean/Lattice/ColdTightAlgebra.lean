module

public import Lattice.ColdTightCore
public import Mathlib.Analysis.Convex.Hull

/-!
# Closure of tight families under composition and averages

The sum of two finite Fourier windows controls a product. Convex
combinations preserve the same error bound and require no enlargement.
-/

@[expose] public section
noncomputable section
open Set Filter Topology InnerProductSpace ContinuousLinearMap
open scoped Classical InnerProductSpace lp
namespace Lattice.ColdTight

open Lattice.LatticeFourier (Torus basis)

variable {d : Type*} [Fintype d]

def sumWindow (S T : Finset (Index d)) : Finset (Index d) :=
  (S.product T).image (fun p => p.1+p.2)

theorem window_add_subset (S T : Finset (Index d)) (j h : Index d) (hs : h∈S) :
    window T (j+h) ⊆ window (sumWindow S T) j := by
  intro i hi
  change i-(j+h) ∈ T at hi
  change i-j ∈ sumWindow S T
  exact Finset.mem_image.mpr ⟨(h,i-(j+h)),Finset.mem_product.mpr ⟨hs,hi⟩,by
    funext k; simp only [Pi.add_apply,Pi.sub_apply]; omega⟩

theorem basis_norm (j : Index d) : ‖basis d j‖ = 1 := (basis d).orthonormal.norm_eq_one j

theorem coefficient_norm_le (v : Torus d) (j : Index d) : ‖(basis d).repr v j‖ ≤ ‖v‖ := by
  rw [HilbertBasis.repr_apply_apply]
  simpa only [basis_norm,one_mul] using norm_inner_le_norm (basis d j) v

theorem contraction_apply_basis (A : Op d) (hA : ‖A‖≤1) (j : Index d) : ‖A (basis d j)‖≤1 := by
  exact (A.le_opNorm _).trans (by simpa only [basis_norm,mul_one] using hA)

theorem tail_product_bound {A B : Op d} (hA : ‖A‖≤1) (hB : ‖B‖≤1)
    (S T : Finset (Index d)) (j : Index d) {ε δ : ℝ}
    (_hδ : 0 ≤ δ) (hS : ‖localTail S j (B (basis d j))‖≤ε)
    (hT : ∀ h : Index d, h∈S → ‖localTail T (j+h) (A (basis d (j+h)))‖≤δ) :
    ‖localTail (sumWindow S T) j ((A*B) (basis d j))‖ ≤ (S.card:ℝ)*δ + ε := by
  let v := B (basis d j)
  let W := localTail (sumWindow S T) j
  have hv : ‖v‖≤1 := contraction_apply_basis B hB j
  have hfirst : ‖W (A (localClip S j v))‖ ≤ (S.card:ℝ)*δ := by
    rw [local_clip_sum,map_sum,map_sum]
    simp only [map_smul]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ S, δ := by
        apply Finset.sum_le_sum
        intro h hs
        rw [norm_smul]
        have c := (coefficient_norm_le v (j+h)).trans hv
        have ht : ‖W (A (basis d (j+h)))‖ ≤ δ :=
          (local_tail_mono (window_add_subset S T j h hs) _).trans (hT h hs)
        exact (mul_le_mul c ht (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = _ := by simp [nsmul_eq_mul]
  have hsecond : ‖W (A (localTail S j v))‖ ≤ ε := by
    exact (local_tail_contract _ _ _).trans ((A.le_of_opNorm_le hA _).trans (by simpa only [one_mul] using hS))
  have he : W (A v) = W (A (localClip S j v)) + W (A (localTail S j v)) := by
    rw [← map_add,← map_add, local_decomp]
  change ‖W (A v)‖ ≤ _
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add hfirst hsecond)

def productFamily (F G : Set (Op d)) : Set (Op d) := Set.image2 (· * ·) F G

theorem tight_product {F G : Set (Op d)} (hF : Tight F) (hG : Tight G) : Tight (productFamily F G) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨A,hA,B,hB,rfl⟩
    refine (norm_mul_le _ _).trans ?_
    have h := mul_le_mul (hF.contraction A hA) (hG.contraction B hB) (norm_nonneg B) zero_le_one
    simpa only [one_mul] using h
  intro ε hε
  obtain ⟨S,hS⟩ := hG.tail (ε/2) (half_pos hε)
  let δ := ε/2/((S.card:ℝ)+1)
  have hδ : 0 < δ := by positivity
  obtain ⟨T,hT⟩ := hF.tail δ hδ
  refine ⟨sumWindow S T,?_⟩
  rintro _ ⟨A,hA,B,hB,rfl⟩ j
  refine (tail_product_bound (hF.contraction A hA) (hG.contraction B hB) S T j hδ.le
    (hS B hB j) (fun h _ => hT A hA (j+h))).trans ?_
  have h : ((S.card:ℝ)+1)*δ = ε/2 := by
    unfold δ
    rw [mul_comm,div_mul_cancel₀ _ (by positivity)]
  linarith

theorem convex_window (S : Finset (Index d)) (ε : ℝ) :
    Convex ℝ {A : Op d | ‖A‖≤1 ∧ ∀ j : Index d, ‖localTail S j (A (basis d j))‖≤ε} := by
  intro A hA B hB a b ha hb hab
  change ‖A‖≤1 ∧ _ at hA
  change ‖B‖≤1 ∧ _ at hB
  refine ⟨?_,fun j => ?_⟩
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left hA.1 ha) (mul_le_mul_of_nonneg_left hB.1 hb)).trans_eq
      (by simpa only [mul_one] using hab)
  · have he : localTail S j ((a • A + b • B) (basis d j)) =
        a • localTail S j (A (basis d j)) + b • localTail S j (B (basis d j)) := by
      simp only [add_apply,smul_apply,map_add,map_smul_of_tower]
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hA.2 j) ha)
      (mul_le_mul_of_nonneg_left (hB.2 j) hb)).trans_eq (by rw [← add_mul,hab,one_mul])

theorem tight_convexHull {F : Set (Op d)} (hF : Tight F) : Tight (convexHull ℝ F) := by
  have h (ε : ℝ) (hε : 0 < ε) : ∃ S : Finset (Index d),
      ∀ A ∈ convexHull ℝ F, ‖A‖ ≤ 1 ∧ ∀ j, ‖localTail S j (A (basis d j))‖ ≤ ε := by
    obtain ⟨S,hS⟩ := hF.tail ε hε
    refine ⟨S,?_⟩
    have hsub : F ⊆ {A : Op d | ‖A‖≤1 ∧ ∀ j : Index d, ‖localTail S j (A (basis d j))‖≤ε} :=
      fun A hA => ⟨hF.contraction A hA,hS A hA⟩
    exact convexHull_min hsub (convex_window S ε)
  refine ⟨fun A hA => ?_,fun ε hε => ?_⟩
  · obtain ⟨S,hS⟩ := h 1 zero_lt_one
    exact (hS A hA).1
  · obtain ⟨S,hS⟩ := h ε hε
    exact ⟨S,fun A hA => (hS A hA).2⟩

theorem tight_empty : Tight (∅ : Set (Op d)) := by
  exact ⟨by simp,fun _ _ => ⟨∅,by simp⟩⟩

theorem tight_finset_union {ι : Type*} (J : Finset ι) (F : ι → Set (Op d))
    (hF : ∀ j∈J, Tight (F j)) : Tight (⋃ j∈J, F j) := by
  induction J using Finset.induction_on with
  | empty => simpa using (tight_empty (d:=d))
  | insert a J ha ih =>
    rw [Finset.set_biUnion_insert]
    exact tight_union (hF a (Finset.mem_insert_self _ _))
      (ih (fun j hj => hF j (Finset.mem_insert_of_mem hj)))

theorem tight_one : Tight ({1}:Set (Op d)) := by
  apply tight_diag
  · intro A hA
    have h : A=1 := hA
    rw [h]
    exact (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℂ (Torus d)‖≤1)
  · intro A hA j
    have h : A=1 := hA
    exact ⟨1,by simp [h]⟩

def products (F : Set (Op d)) : ℕ → Set (Op d)
  | 0 => {1}
  | n+1 => productFamily F (products F n)

theorem tight_products {F : Set (Op d)} (hF : Tight F) (n : ℕ) : Tight (products F n) := by
  induction n with
  | zero => exact tight_one
  | succ n ih => exact tight_product hF ih

theorem list_mem_products (F : Set (Op d)) (l : List (Op d)) (h : ∀ A∈l, A∈F) :
    l.prod ∈ products F l.length := by
  induction l with
  | nil => simp [products]
  | cons A l ih =>
    exact ⟨A,h A (by simp),l.prod,ih (fun B hB => h B (by simp [hB])),rfl⟩

end Lattice.ColdTight
