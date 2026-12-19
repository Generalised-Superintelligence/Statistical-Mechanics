module

public import Dipolar.MarkedJump

/-!
# Six unit corners hit at least six lines

A set of six points hitting only five lines fills a two-by-three
box. One direction would contain three unit entries on a single
line. Their sum cannot be zero.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip Dipolar.Corners Dipolar.Moments
open Dipolar.SparseCorners Dipolar.CornerArray Dipolar.MarkedLines
open Dipolar.SpectralGap (sign)
open Dipolar.PlaneEnergy (neel sign_add sign_square)
open scoped Classical
namespace Dipolar.SixCorners

def active (u : Array2) (l r : ℤ) :=
  (Ico l r ×ˢ Ico l r).filter (fun a => entry u a.1 a.2 ≠ 0)

variable {l r : ℤ} {u : Array2} {A : Finset Site} {S T : Finset ℤ}

theorem zero (b : l < r) (v : padded u l r) (i : ℤ) :
    ∑ j ∈ Ico l r, entry u i j = 0 := by
  let f := fun j => (u (i+1) j - u i j)/2
  have w : entry u i = RowVariation.slope f := by
    funext j
    unfold entry SparseCorners.mixed RowVariation.slope f
    ring
  have z (j : ℤ) (h : j ≤ l+1 ∨ r ≤ j) : f j = 0 := by
    have k (a : ℤ) : u a j = 0 := by
      by_contra e
      obtain ⟨_,_,d,g⟩ := v a j e
      omega
    simp [f,k]
  rw [w,RowVariation.telescope b.le,z r (by omega),z l (by omega),sub_self]

theorem three {g : ℤ → ℝ} (s : ∑ i ∈ Ico l r, g i = 0)
    (k : T ⊆ Ico l r) (a : T.card = 3)
    (e : ∀ i ∈ T, g i = 1 ∨ g i = -1) (v : ∀ i ∈ Ico l r, i ∉ T → g i = 0) :
    False := by
  have t := (sum_subset k v).trans s
  obtain ⟨x,y,z,h,j,q,rfl⟩ := card_eq_three.mp a
  rw [sum_insert (by simp [h,j]),sum_insert (by simp [q]),sum_singleton] at t
  rcases e x (by simp) with a|a <;> rcases e y (by simp) with d|d <;>
    rcases e z (by simp) with f|f <;> norm_num [a,d,f] at t

theorem unit_entry {a : ℝ} (p : ∃ n : ℤ, a = n) (v : a ≠ 0) (e : a^2 < 2) :
    a = 1 ∨ a = -1 := by
  obtain ⟨n,rfl⟩ := p
  have h : n ≠ 0 := by exact_mod_cast v
  have t : n^2 < 2 := by exact_mod_cast e
  have u : -2 < n ∧ n < 2 := by constructor <;> nlinarith
  exact_mod_cast (show n = 1 ∨ n = -1 by omega)

theorem total (p : integral u) :
    ((active u l r).card:ℝ) ≤ ∑ i ∈ Ico l r ×ˢ Ico l r, entry u i.1 i.2 ^ 2 := by
  have e := sum_le_sum (s := active u l r) (fun i k => RowVariation.unit (p i.1 i.2)
    (mem_filter.mp k).2)
  rw [sum_const,nsmul_eq_mul,mul_one] at e
  exact e.trans (sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => sq_nonneg _)

theorem units (p : integral u) (k : 6 ≤ (active u l r).card)
    (c : ∑ i ∈ Ico l r ×ˢ Ico l r, entry u i.1 i.2 ^ 2 < 7)
    (i : Site) (h : i ∈ active u l r) : entry u i.1 i.2 = 1 ∨ entry u i.1 i.2 = -1 := by
  refine unit_entry (p i.1 i.2) (mem_filter.mp h).2 ?_
  have e := sum_le_sum (s := (active u l r).erase i) (fun j t => RowVariation.unit (p j.1 j.2)
    (mem_filter.mp (mem_of_mem_erase t)).2)
  rw [sum_const,nsmul_eq_mul,mul_one] at e
  have g := sum_le_sum_of_subset_of_nonneg
    (show active u l r ⊆ Ico l r ×ˢ Ico l r from filter_subset ..)
    (f := fun a : Site => entry u a.1 a.2 ^ 2) (fun _ _ _ => sq_nonneg _)
  rw [← sum_erase_add _ _ h] at g
  have d : (5:ℝ) ≤ ((active u l r).erase i).card := by
    rw [card_erase_of_mem h]
    exact_mod_cast (show 5 ≤ (active u l r).card - 1 by omega)
  linarith only [e,c,d,g]

theorem dimensions (k : 6 ≤ A.card)
    (s : (A.image Prod.fst).card + (A.image Prod.snd).card < 6) :
    A = A.image Prod.fst ×ˢ A.image Prod.snd ∧
    ((A.image Prod.fst).card = 3 ∨ (A.image Prod.snd).card = 3) := by
  have a : A ⊆ A.image Prod.fst ×ˢ A.image Prod.snd :=
    fun i e => mem_product.mpr ⟨mem_image_of_mem Prod.fst e,mem_image_of_mem Prod.snd e⟩
  have h := card_le_card a
  rw [card_product] at h
  have u : (A.image Prod.fst).card ≤ 5 := by omega
  refine ⟨eq_of_subset_of_card_le a ?_,?_⟩
  · rw [card_product]
    interval_cases (A.image Prod.fst).card <;> omega
  interval_cases (A.image Prod.fst).card <;> omega

theorem lines (p : integral u) (b : l < r) (v : padded u l r)
    (k : 6 ≤ (active u l r).card)
    (c : ∑ i ∈ Ico l r ×ˢ Ico l r, entry u i.1 i.2 ^ 2 < 7) :
    6 ≤ ((active u l r).image Prod.fst).card + ((active u l r).image Prod.snd).card := by
  by_contra! d
  obtain ⟨e,g⟩ := dimensions k d
  obtain ⟨a,h⟩ := card_pos.mp (show 0 < (active u l r).card by omega)
  obtain ⟨x,y⟩ := mem_product.mp (mem_filter.mp h).1
  have ax := mem_image_of_mem Prod.fst h
  have ay := mem_image_of_mem Prod.snd h
  rcases g with t|t
  · have m : padded (fun i j => u j i) l r := by
      intro i j s
      obtain ⟨a,b,c,d⟩ := v j i s
      exact ⟨c,d,a,b⟩
    have q := zero b m a.2
    simp only [transpose] at q
    apply three q _ t
    · intro i s
      apply units p k c (i,a.2)
      rw [e]
      exact mem_product.mpr ⟨s,ay⟩
    · intro i s f
      by_contra z
      exact f (mem_image_of_mem Prod.fst (show (i,a.2) ∈ active u l r from
        mem_filter.mpr ⟨mem_product.mpr ⟨s,y⟩,z⟩))
    · intro i s
      obtain ⟨a,t,rfl⟩ := mem_image.mp s
      exact (mem_product.mp (mem_filter.mp t).1).1
  apply three (zero b v a.1) _ t
  · intro j s
    apply units p k c (a.1,j)
    rw [e]
    exact mem_product.mpr ⟨ax,s⟩
  · intro j s f
    by_contra z
    exact f (mem_image_of_mem Prod.snd (show (a.1,j) ∈ active u l r from
      mem_filter.mpr ⟨mem_product.mpr ⟨x,s⟩,z⟩))
  · intro j s
    obtain ⟨a,t,rfl⟩ := mem_image.mp s
    exact (mem_product.mp (mem_filter.mp t).1).2

end Dipolar.SixCorners
