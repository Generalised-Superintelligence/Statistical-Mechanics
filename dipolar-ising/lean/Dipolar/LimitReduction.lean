module

public import Dipolar.SixCorners

/-!
# Reduction to a vertical segment at the accumulation exchange

When the mixed difference has at least six nonzero entries,
the extra jump raises the energy lower bound to 3021/2000.
Otherwise the rectangle theorem applies and forces one column.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip Dipolar.Corners Dipolar.Moments
open Dipolar.SparseCorners Dipolar.CornerArray Dipolar.MarkedLines
open Dipolar.SpectralGap (sign)
open Dipolar.PlaneEnergy (neel sign_add sign_square)
open scoped Classical
open Dipolar.LimitStripe (base)
open Dipolar.SixCorners (active)
namespace Dipolar.LimitReduction

variable {l r : ℤ} {A R D : Finset Site} {y : Config}

theorem lower (f : reversal base y R) (n : R.Nonempty)
    (b : l < r) (v : padded (delta base y) l r) (k : 6 ≤ (active (delta base y) l r).card) :
    3021/2000 ≤ ∑ a ∈ Ico l r ×ˢ Ico l r, charge (delta base y) a.1 a.2 := by
  let u := delta base y
  let S := active u l r
  have p : integral u := integer LimitStripe.flat _
  have s : S ⊆ Ico l r ×ˢ Ico l r := filter_subset ..
  have a (i : Site) (h : i ∈ S) : entry u i.1 i.2 ≠ 0 := (mem_filter.mp h).2
  have c : (6:ℝ) ≤ S.card := by exact_mod_cast k
  have t := SixCorners.total (l := l) (r := r) p
  have d := projects p b v s a
  obtain ⟨i,m,j,z,e,g⟩ := LimitStripe.jump f n v
  have w : (i,j) ∈ S := mem_filter.mpr ⟨mem_product.mpr ⟨m,z⟩,e⟩
  have q := MarkedJump.columns p b v s a w g
  change 3021/2000 ≤ ∑ a ∈ Ico l r ×ˢ Ico l r, charge u a.1 a.2
  simp only [charge,sum_add_distrib,← mul_sum]
  rcases lt_or_ge (∑ a ∈ Ico l r ×ˢ Ico l r, entry u a.1 a.2 ^ 2) 7 with x|x
  · have l : (6:ℝ) ≤ ((S.image Prod.fst).card:ℝ) + (S.image Prod.snd).card := by
      exact_mod_cast SixCorners.lines p b v k x
    linarith only [c,t,d,q,l]
  have l : (5:ℝ) ≤ ((S.image Prod.fst).card:ℝ) + (S.image Prod.snd).card := by
    exact_mod_cast StaggeredReduction.count k
  linarith only [x,l,d,q]

theorem sparse (t : Agrees D base y) (z : y ≠ base) (e : difference threshold D base y < 3021/2000) :
    SparseCorners.sparse (delta base y) := by
  obtain ⟨R,n,f⟩ := NeelBoundary.support t z
  have h : limited (delta base y) (D.image Prod.fst) (D.image Prod.snd) := by
    intro i j v
    have u : (i,j) ∈ D := by_contra fun l => (changed _ _ _ _).mp v (t _ l)
    exact ⟨mem_image_of_mem Prod.fst u,mem_image_of_mem Prod.snd u⟩
  intro A a
  obtain ⟨l,r,b,v,s⟩ := MarkedLines.choose h A
  have k : A ⊆ active (delta base y) l r :=
    fun i x => mem_filter.mpr ⟨s x,div_ne_zero (a i x) (by norm_num)⟩
  by_contra! d
  exact e.not_ge ((lower f n b v (d.trans (card_le_card k))).trans (LimitStripe.price t _))

theorem column {p : Site} {m n : ℕ} (u : 0 < m) (v : 0 < n)
    (b : alternating base (boxAt p m n)) : m = 1 := by
  by_contra a
  have t : p ∈ boxAt p m n := by simp only [boxAt,mem_product,mem_Ico]; omega
  have s : (p.1+1,p.2) ∈ boxAt p m n := by simp only [boxAt,mem_product,mem_Ico]; omega
  have q (i : Site) : neel i * spin i base = sign i.1 := by
    obtain ⟨i,j⟩ := i
    simp only [neel,LimitStripe.read,mul_assoc,sign_square,mul_one]
  have r := b _ t _ s
  simp only [q,sign_add,SpectralGap.sign_one] at r
  have h := SpectralGap.sign_norm p.1
  rw [show sign p.1 = 0 by linarith only [r],norm_zero] at h
  norm_num at h

theorem segment (t : Agrees D base y) (z : y ≠ base)
    (e : difference threshold D base y < 3021/2000) :
    ∃ p n, 0 < n ∧ reversal base y (boxAt p 1 n) ∧ alternating base (boxAt p 1 n) := by
  have h : limited (delta base y) (D.image Prod.fst) (D.image Prod.snd) := by
    intro i j v
    have u : (i,j) ∈ D := by_contra fun l => (changed _ _ _ _).mp v (t _ l)
    exact ⟨mem_image_of_mem Prod.fst u,mem_image_of_mem Prod.snd u⟩
  obtain ⟨p,m,n,u,v,f,b⟩ := rectangle_of_sparse h z (sparse t z e)
  obtain rfl := column u v b
  exact ⟨p,n,v,f,b⟩

end Dipolar.LimitReduction
