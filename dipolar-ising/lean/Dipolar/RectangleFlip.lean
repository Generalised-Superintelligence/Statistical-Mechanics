module

public import Dipolar.SparseCorners

/-!
# Changes below the six-plaquette threshold

Removing the checkerboard sign turns the change of the plaquette
sum into a mixed difference. The rectangle lemma then determines both
the support and the pattern of the spins before the reversal.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.PlaneEnergy
open Dipolar.SpectralGap Dipolar.StrongPlaquette Dipolar.Corners
open Dipolar.FiniteChange Dipolar.PatternTable Dipolar.SparseCorners
open scoped Classical
namespace Dipolar.RectangleFlip

def boxAt (a : Site) (m n : ℕ) := Ico a.1 (a.1+m) ×ˢ Ico a.2 (a.2+n)

def alternating (x : Config) (R : Finset Site) :=
  ∀ i ∈ R, ∀ j ∈ R, neel i * spin i x = neel j * spin j x

def reversal (x y : Config) (R : Finset Site) := ∀ i, y i ≠ x i ↔ i ∈ R

def delta (x y : Config) (i j : ℤ) :=
  sign i * sign j * (spin (i,j) x - spin (i,j) y)

variable {x y : Config} {D : Finset Site}

theorem changed (x y : Config) (i j : ℤ) : delta x y i j ≠ 0 ↔ y (i,j) ≠ x (i,j) := by
  have h : sign i * sign j ≠ 0 := by
    intro e
    have m := congrArg norm e
    rw [norm_mul,sign_norm,sign_norm,norm_zero] at m
    norm_num at m
  rw [delta,mul_ne_zero_iff,and_iff_right h,sub_ne_zero]
  unfold spin
  cases x (i,j) <;> cases y (i,j) <;> norm_num

theorem value (p : Site) (e : y p ≠ x p) :
    delta x y p.1 p.2 = 2 * (neel p * spin p x) := by
  have r : spin p y = -spin p x := by
    unfold spin
    cases h : y p <;> cases l : x p <;> norm_num <;> exact e (h.trans l.symm)
  simp only [delta,Prod.mk.eta,r,neel]
  ring

theorem points (k : family true c₁ x) (p : Site)
    (e : mixed (delta x y) p.1 p.2 ≠ 0) : total (shift p y) ≠ 0 := by
  have w : LinePhase.band true c₁ 1 :=
    (GibbsStability.widths (by decide : 0 < 1) true).mpr (.inl rfl)
  rw [← staggered w] at k
  have f := (CheckerLaw.local_iff (Or.inr w) |>.mp k).1 p
  rintro h
  obtain ⟨i,j⟩ := p
  simp only [total,spin_shift,zero_add,east,north,Prod.mk_add_mk,add_comm (1:ℤ)] at h f
  apply e
  simp only [SparseCorners.mixed,delta,sign_add,SpectralGap.sign_one]
  linear_combination sign i * sign j * (f - h)

theorem small (k : family true c₁ x) (a : Agrees D x y)
    (v : difference c₁ D x y < 273/200) : sparse (delta x y) := by
  intro A h
  have t := SquareCharge.lower k a (A := A) (fun p r => points k p (h p r))
  by_contra! j
  have b : (6:ℝ) ≤ A.card := by exact_mod_cast j
  linarith only [t,v,b]

theorem rectangle_of_sparse {S T : Finset ℤ} (f : limited (delta x y) S T) (z : y ≠ x) (v : sparse (delta x y)) :
    ∃ p m n, 0 < m ∧ 0 < n ∧ reversal x y (boxAt p m n) ∧ alternating x (boxAt p m n) := by
  obtain ⟨⟨i,j⟩,t⟩ := Function.ne_iff.mp z
  obtain ⟨p,q,c,d,u,g⟩ := SparseCorners.rectangle f v ⟨i,j,(changed _ _ _ _).mpr t⟩
  let m := (q.1-p.1+1).toNat
  let n := (q.2-p.2+1).toNat
  have eq (r : Site) : delta x y r.1 r.2 =
      if r ∈ boxAt p m n then delta x y p.1 p.2 else 0 := by
    rw [g r.1 r.2,Prod.mk.eta]
    have b : r ∈ Icc p.1 q.1 ×ˢ Icc p.2 q.2 ↔ r ∈ boxAt p m n := by
      simp only [mem_product,mem_Icc,boxAt,mem_Ico,m,n]
      omega
    simp only [b]
  have b : reversal x y (boxAt p m n) := by
    rintro ⟨i,j⟩
    rw [← changed,show delta x y i j = _ from eq (i,j)]
    by_cases e : (i,j) ∈ boxAt p m n <;> simp [e,u]
  refine ⟨p,m,n,by unfold m; omega,by unfold n; omega,b,?_⟩
  intro l hl r hr
  have i := eq l
  have j := eq r
  rw [ite_eq_left hl,value l ((b l).mpr hl)] at i
  rw [ite_eq_left hr,value r ((b r).mpr hr)] at j
  linarith only [i,j]

theorem rectangle (k : family true c₁ x) (a : Agrees D x y)
    (z : y ≠ x) (v : difference c₁ D x y < 273/200) :
    ∃ p m n, 0 < m ∧ 0 < n ∧ reversal x y (boxAt p m n) ∧ alternating x (boxAt p m n) := by
  have f : limited (delta x y) (D.image Prod.fst) (D.image Prod.snd) := by
    intro i j e
    have u : (i,j) ∈ D := by_contra fun l => (changed _ _ _ _).mp e (a _ l)
    exact ⟨mem_image_of_mem Prod.fst u,mem_image_of_mem Prod.snd u⟩
  exact rectangle_of_sparse f z (small k a v)

end Dipolar.RectangleFlip
