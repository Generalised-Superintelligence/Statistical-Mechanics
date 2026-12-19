module

public import Dipolar.LimitStripe

/-!
# An extra two units of squared variation

An integer-valued walk with equal endpoints pays at least six
in squared increments if one jump has absolute value at least two.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip Dipolar.Corners Dipolar.Moments
open Dipolar.SparseCorners Dipolar.CornerArray Dipolar.MarkedLines
open Dipolar.SpectralGap (sign)
open Dipolar.PlaneEnergy (neel sign_add sign_square)
open scoped Classical
open Dipolar.RowVariation (slope)
namespace Dipolar.MarkedJump

variable {l r i j : ℤ} {u : Array2} {S : Finset ℤ} {A : Finset Site}

theorem walk {g : ℤ → ℝ} (p : RowVariation.integral g) (t : i ∈ Ico l r)
    (b : g l = g r) (z : 2 ≤ |slope g i|) : 6 ≤ ∑ k ∈ Ico l r, slope g k ^ 2 := by
  have h := sum_erase_add _ (slope g) t
  have e := mem_Ico.mp t
  rw [RowVariation.telescope (e.1.trans e.2.le),b,sub_self] at h
  have a := (abs_sum_le_sum_abs (slope g) ((Ico l r).erase i)).trans
    (sum_le_sum fun j _ => RowVariation.norm (RowVariation.integer p j))
  rw [eq_neg_of_add_eq_zero_left h,abs_neg] at a
  rw [← sum_erase_add _ _ t]
  nlinarith only [sq_abs (slope g i),z,a]

theorem ends (v : padded u l r) (i : ℤ) : entry u i l = entry u i r := by
  have k (a b : ℤ) (h : b ≤ l+1 ∨ r ≤ b) : u a b = 0 := by
    by_contra e
    obtain ⟨_,_,d,g⟩ := v a b e
    omega
  simp only [entry,SparseCorners.mixed,k _ _ (show l ≤ l+1 ∨ r ≤ l by omega),
    k _ _ (show l+1 ≤ l+1 ∨ r ≤ l+1 by omega),k _ _ (show r ≤ l+1 ∨ r ≤ r by omega),
    k _ _ (show r+1 ≤ l+1 ∨ r ≤ r+1 by omega)]

theorem rows (p : integral u) (b : l < r) (v : padded u l r)
    (s : S ⊆ Ico l r) (q : ∀ k ∈ S, ∃ j ∈ Ico l r, entry u k j ≠ 0)
    (a : i ∈ S) (t : j ∈ Ico l r) (z : 2 ≤ |slope (entry u i) j|) :
    (S.card:ℝ)*4+2 ≤ ∑ k ∈ Ico l r, ∑ j ∈ Ico l r, slope (entry u k) j ^ 2 := by
  have h := sum_le_sum (s := S.erase i) (fun k e => row p b v k (q k (mem_of_mem_erase e)))
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem a,Nat.cast_sub (card_pos.mpr ⟨i,a⟩),Nat.cast_one] at h
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg s fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  rw [← sum_erase_add _ _ a]
  linarith only [h,walk (p i) t (ends v i) z]

theorem columns (p : integral u) (b : l < r) (v : padded u l r)
    (s : A ⊆ Ico l r ×ˢ Ico l r) (k : ∀ a ∈ A, entry u a.1 a.2 ≠ 0)
    (w : (i,j) ∈ A) (z : 2 ≤ |slope (fun d => entry u d j) i|) :
    ((A.image Prod.snd).card:ℝ)*4+2 ≤
      ∑ a ∈ Ico l r ×ˢ Ico l r, slope (fun d => entry u d a.2) a.1 ^ 2 := by
  have m : padded (fun i j => u j i) l r := by
    intro i j h
    obtain ⟨a,b,c,d⟩ := v j i h
    exact ⟨c,d,a,b⟩
  rw [sum_product_right]
  have h := rows (S := A.image Prod.snd) p.transpose b m (by
    intro j e
    obtain ⟨a,t,rfl⟩ := mem_image.mp e
    exact (mem_product.mp (s t)).2) (by
      intro j e
      obtain ⟨a,t,rfl⟩ := mem_image.mp e
      exact ⟨a.1,(mem_product.mp (s t)).1,by rw [transpose]; exact k a t⟩)
    (mem_image_of_mem Prod.snd w) (mem_product.mp (s w)).1
    (by simpa only [RowVariation.slope,transpose] using z)
  simpa only [RowVariation.slope,transpose] using h

end Dipolar.MarkedJump
