module

public import Dipolar.CornerArray

/-!
# Amplifying the mixed-difference charge

Use a padded interval in both directions. Every row hit by the
marked set contributes at least four in the vertical variation,
and every column contributes as much in the horizontal variation.
-/

@[expose] public section
noncomputable section
open Finset
open Dipolar.PlaneKernel (Site)
open Dipolar.SparseCorners Dipolar.CornerArray
namespace Dipolar.MarkedLines

def padded (u : Array2) (l r : ℤ) :=
  ∀ i j, u i j ≠ 0 → l+1 < i ∧ i < r ∧ l+1 < j ∧ j < r

variable {u : Array2} {l r : ℤ} {A : Finset Site} {S T : Finset ℤ}

theorem choose (f : limited u S T) (A : Finset Site) :
    ∃ l r : ℤ, l < r ∧ padded u l r ∧ A ⊆ Ico l r ×ˢ Ico l r := by
  let B := insert (0:ℤ) (S ∪ T ∪ A.image Prod.fst ∪ A.image Prod.snd)
  obtain ⟨l,b⟩ := B.exists_ge
  obtain ⟨r,c⟩ := B.exists_le
  have v := b 0 (mem_insert_self ..)
  have w := c 0 (mem_insert_self ..)
  have d (i : ℤ) (h : i ∈ B) : l-2+1 < i ∧ i < r+1 := by
    have := b i h
    have := c i h
    omega
  refine ⟨l-2,r+1,by omega,?_,?_⟩
  · intro i j h
    have x := d i (by simp [B,(f i j h).1])
    have y := d j (by simp [B,(f i j h).2])
    exact ⟨x.1,x.2,y⟩
  intro a h
  have x := d a.1 (by simp [B,mem_image_of_mem Prod.fst h])
  have y := d a.2 (by simp [B,mem_image_of_mem Prod.snd h])
  rw [mem_product,mem_Ico,mem_Ico]
  omega

theorem row (p : integral u) (b : l < r) (v : padded u l r) (i : ℤ)
    (q : ∃ j ∈ Ico l r, entry u i j ≠ 0) :
    4 ≤ ∑ j ∈ Ico l r, RowVariation.slope (entry u i) j ^ 2 := by
  let f := fun j => (u (i+1) j - u i j)/2
  have w : entry u i = RowVariation.slope f := by
    funext j
    unfold entry mixed RowVariation.slope f
    ring
  have z (j : ℤ) (h : j ≤ l+1 ∨ r ≤ j) : f j = 0 := by
    have k (a : ℤ) : u a j = 0 := by
      by_contra e
      obtain ⟨_,_,d,g⟩ := v a j e
      omega
    simp [f,k]
  refine RowVariation.lower ?_ q ?_ (p i)
  · rw [w,RowVariation.telescope b.le,z r (by omega),z l (by omega),sub_self]
  rw [w,RowVariation.slope,RowVariation.slope,z l (by omega),z (l+1) (by omega),
    z r (by omega),z (r+1) (by omega)]

theorem rows (p : integral u) (b : l < r) (v : padded u l r)
    (s : S ⊆ Ico l r) (q : ∀ i ∈ S, ∃ j ∈ Ico l r, entry u i j ≠ 0) :
    (S.card:ℝ)*4 ≤ ∑ i ∈ Ico l r, ∑ j ∈ Ico l r, RowVariation.slope (entry u i) j ^ 2 := by
  have h := sum_le_sum (s := S) (fun i e => row p b v i (q i e))
  rw [sum_const,nsmul_eq_mul] at h
  exact h.trans (sum_le_sum_of_subset_of_nonneg s fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)

theorem projects (p : integral u) (b : l < r) (v : padded u l r)
    (s : A ⊆ Ico l r ×ˢ Ico l r) (k : ∀ a ∈ A, entry u a.1 a.2 ≠ 0) :
    ((A.image Prod.fst).card:ℝ)*4 ≤
      ∑ z ∈ Ico l r ×ˢ Ico l r, RowVariation.slope (entry u z.1) z.2 ^ 2 := by
  rw [sum_product]
  apply rows p b v
  · intro i e
    obtain ⟨a,t,rfl⟩ := mem_image.mp e
    exact (mem_product.mp (s t)).1
  intro i e
  obtain ⟨a,t,rfl⟩ := mem_image.mp e
  exact ⟨a.2,(mem_product.mp (s t)).2,k a t⟩

theorem columns (p : integral u) (b : l < r) (v : padded u l r)
    (s : A ⊆ Ico l r ×ˢ Ico l r) (k : ∀ a ∈ A, entry u a.1 a.2 ≠ 0) :
    ((A.image Prod.snd).card:ℝ)*4 ≤
      ∑ z ∈ Ico l r ×ˢ Ico l r, RowVariation.slope (fun i => entry u i z.2) z.1 ^ 2 := by
  have m : padded (fun i j => u j i) l r := by
    intro i j h
    obtain ⟨a,b,c,d⟩ := v j i h
    exact ⟨c,d,a,b⟩
  rw [sum_product_right]
  have t := rows (S := A.image Prod.snd) p.transpose b m (by
    intro i e
    obtain ⟨a,t,rfl⟩ := mem_image.mp e
    exact (mem_product.mp (s t)).2) (by
      intro i e
      obtain ⟨a,t,rfl⟩ := mem_image.mp e
      exact ⟨a.1,(mem_product.mp (s t)).1,by rw [transpose]; exact k a t⟩)
  simpa only [RowVariation.slope,transpose] using t

end Dipolar.MarkedLines
