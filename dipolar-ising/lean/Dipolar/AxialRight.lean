module

public import Dipolar.CornerShape

/-!
# The width-one stripe at its right endpoint

The exterior witnesses exclude six or more corners. For a
single-row change every site gives both triangles, so a second
site already excludes the minimum. No enumeration is needed.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip Dipolar.SparseCorners
open Dipolar.Neighbours Dipolar.FilterMoments
open Dipolar.Corners (east north)
open Dipolar.LocalTriangle (test planar)
open Dipolar.FirstBand (s)
open scoped Classical
open Dipolar.SpectralGap (sign sign_neg sign_one)
open Dipolar.PlaneEnergy (sign_add sign_square)
open Dipolar.LimitStripe (base read)
open Dipolar.OrdinaryWitness
open Dipolar.LimitEnergy (spinCost)
open Dipolar.KernelBounds (kernel_pos kernel_sum)
open Dipolar.AxialSupport
open Dipolar.CornerShape (change)
namespace Dipolar.AxialRight

theorem flat : CornerShape.flat base := by
  rintro ⟨i,j⟩
  rw [corner_eq,SparseCorners.mixed]
  simp only [LimitStripe.read]
  ring

variable {D R : Finset Site} {y : Config} {i j : ℤ}

theorem reduce (g : Agrees D base y) (z : y ≠ base) (h : difference (s 1) D base y < 191/100) :
    sparse (change base y) := by
  obtain ⟨R,p,f⟩ := NeelBoundary.support g z
  obtain ⟨A,a,v⟩ := external f p
  obtain ⟨u,t⟩ := AxialSupport.entry f p (.inl rfl : (1:ℤ) = 1 ∨ (1:ℤ) = -1)
  obtain ⟨w,l⟩ := AxialSupport.entry f p (.inr rfl : (-1:ℤ) = 1 ∨ (-1:ℤ) = -1)
  intro E e
  have q := price_count (B := {u}) (C := {w}) (E := E) optimal g v
    (by simpa using t) (by simpa using l) (fun i r => CornerShape.mark flat i (e _ r))
  rw [a,card_singleton,card_singleton] at q
  push_cast at q
  by_contra! k
  have : (6:ℝ) ≤ E.card := by exact_mod_cast k
  linarith only [q,h,this]

theorem one_row (g : Agrees D base y) (z : y ≠ base) (h : sparse (change base y)) :
    ∃ R : Finset Site, R.Nonempty ∧ reversal base y R ∧ ∀ p ∈ R, ∀ q ∈ R, p.2 = q.2 := by
  obtain ⟨a,b,u,v,f,t⟩ := CornerShape.rectangle g z h
  have k : a.2 = b.2 := by
    by_contra e
    have r := t (a.1,a.2+1) (by simp [u]; omega)
    rw [LimitStripe.read,AxialSupport.next] at r
    have m : spin a base = sign a.2 := LimitStripe.read a.1 a.2
    rw [m] at r
    have p : sign a.2 = 0 := by linarith only [r]
    simpa [p] using sign_square a.2
  refine ⟨_,⟨a,by simp [u,v]⟩,f,?_⟩
  intro p h q l
  simp only [mem_product,mem_Icc] at h l
  omega

theorem many (f : reversal base y R) (v : ∀ p ∈ R, ∀ q ∈ R, p.2 = q.2)
    {r : ℤ} (h : r = 1 ∨ r = -1) :
    ∃ B : Finset Site, B.card = R.card ∧ ∀ i ∈ B, 4 ≤ triangle (shift i y) r := by
  refine ⟨R.image (fun p => p-(2,r)),card_image_of_injective _ (sub_left_injective),?_⟩
  intro p t
  obtain ⟨⟨i,j⟩,m,rfl⟩ := mem_image.mp t
  apply marker f m h
  · intro e
    have q : j = j-r := v _ m _ e
    omega
  intro e
  have q : j = j+r := v _ m _ e
  omega

theorem isolated (g : Agrees D base y) (z : y ≠ base) (h : difference (s 1) D base y < 191/100) :
    AxialField.point y := by
  obtain ⟨R,p,f,k⟩ := one_row g z (reduce g z h)
  obtain ⟨A,a,v⟩ := external f p
  obtain ⟨B,b,t⟩ := many f k (.inl rfl : (1:ℤ) = 1 ∨ (1:ℤ) = -1)
  obtain ⟨C,c,l⟩ := many f k (.inr rfl : (-1:ℤ) = 1 ∨ (-1:ℤ) = -1)
  obtain ⟨E,e,u⟩ := CornerShape.at_least_four g z flat
  have q := price_count optimal g v t l u
  rw [a,b,c,e] at q
  push_cast at q
  have m : R.card < 2 := by
    by_contra! d
    have : (2:ℝ) ≤ R.card := by exact_mod_cast d
    linarith only [q,h,this]
  have a := card_pos.mpr p
  obtain ⟨j,w⟩ := card_eq_one.mp (show R.card = 1 by omega)
  refine ⟨j,?_⟩
  have d : boxAt j 1 1 = R := by
    rw [w]
    ext ⟨i,l⟩
    simp [boxAt,Prod.ext_iff]
    omega
  rwa [d]

theorem endpoint : AxialBand.right := by
  intro D y g z v
  exact upper.trans_le (le_trans (by norm_num : (19:ℝ)/10 ≤ 191/100)
    (le_of_not_gt (mt (isolated g z) v)))

theorem minimum {J : ℝ} (p : Moments.threshold ≤ J) (q : J ≤ s 1)
    (g : Agrees D base y) (z : y ≠ base) :
    AxialBand.level J ≤ difference J D base y ∧
      (difference J D base y = AxialBand.level J ↔ AxialBand.winner J y) :=
  AxialBand.minimum endpoint p q g z

end Dipolar.AxialRight
