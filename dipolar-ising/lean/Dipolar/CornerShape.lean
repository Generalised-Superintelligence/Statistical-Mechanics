module

public import Dipolar.AxialSupport

/-!
# Mixed differences of an ordinary stripe change

Every nonzero finite array marks four sites. With fewer than six
marked sites it is constant on a rectangle and zero elsewhere.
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
open Dipolar.OrdinaryWitness
namespace Dipolar.CornerShape

def change (x y : Config) (i j : ℤ) := spin (i,j) x - spin (i,j) y
def flat (x : Config) := ∀ i : Site, corner (shift i x) = 0

variable {x y : Config} {D R : Finset Site} {S T : Finset ℤ} {u : Array2}

theorem present (x y : Config) (i j : ℤ) : change x y i j ≠ 0 ↔ y (i,j) ≠ x (i,j) := by
  unfold change spin
  cases x (i,j) <;> cases y (i,j) <;> norm_num

theorem bounded (g : Agrees D x y) :
    limited (change x y) (D.image Prod.fst) (D.image Prod.snd) := by
  intro i j h
  have e : (i,j) ∈ D := by_contra fun k => (present ..).mp h (g _ k)
  exact ⟨mem_image_of_mem Prod.fst e,mem_image_of_mem Prod.snd e⟩

theorem nonzero (z : y ≠ x) : ∃ i j, change x y i j ≠ 0 := by
  obtain ⟨⟨i,j⟩,h⟩ := Function.ne_iff.mp z
  exact ⟨i,j,(present ..).mpr h⟩

theorem mark (b : flat x) (k : Site) (e : SparseCorners.mixed (change x y) k.1 k.2 ≠ 0) :
    corner (shift k y) ≠ 0 := by
  rcases k with ⟨i,j⟩
  have h := b (i,j)
  intro t
  apply e
  rw [corner_eq] at h t
  simp only [SparseCorners.mixed,change] at h t ⊢
  linarith only [h,t]

theorem four (f : limited u S T) (p : ∃ i j, u i j ≠ 0) :
    ∃ E : Finset Site, E.card = 4 ∧ ∀ k ∈ E, SparseCorners.mixed u k.1 k.2 ≠ 0 := by
  have g (i : ℤ) (e : u i ≠ 0) : i ∈ S := by
    obtain ⟨j,b⟩ := Function.ne_iff.mp e
    exact (f i j b).1
  obtain ⟨i,j,h⟩ := p
  obtain ⟨l,r,v,a,b,e⟩ := endpoints u g ⟨i,fun t => h (congrFun t j)⟩
  have m : u (l-1) = 0 := by
    by_contra t
    have := mem_Icc.mp (e _ t)
    omega
  have n : u (r+1) = 0 := by
    by_contra t
    have := mem_Icc.mp (e _ t)
    omega
  obtain ⟨c,d,k,t,w⟩ := SparseCorners.pair f (i:=l-1) (by simpa [m] using a.symm)
  obtain ⟨s,o,h',i',j'⟩ := SparseCorners.pair f (i:=r) (by simpa [n] using b)
  refine ⟨{(l-1,c),(l-1,d),(r,s),(r,o)},?_,?_⟩
  · simp [k,h',show l-1 ≠ r by omega]
  intro z g
  simp only [mem_insert,mem_singleton] at g
  rcases g with rfl|rfl|rfl|rfl
  · exact t
  · exact w
  · exact i'
  exact j'

theorem at_least_four (g : Agrees D x y) (z : y ≠ x) (b : flat x) :
    ∃ E : Finset Site, E.card = 4 ∧ ∀ k ∈ E, corner (shift k y) ≠ 0 := by
  obtain ⟨E,h,e⟩ := four (bounded g) (nonzero z)
  exact ⟨E,h,fun k t => mark b k (e _ t)⟩

theorem rectangle (g : Agrees D x y) (z : y ≠ x) (h : sparse (change x y)) :
    ∃ a b : Site, a.1 ≤ b.1 ∧ a.2 ≤ b.2 ∧
      reversal x y (Icc a.1 b.1 ×ˢ Icc a.2 b.2) ∧
      ∀ p ∈ Icc a.1 b.1 ×ˢ Icc a.2 b.2, spin p x = spin a x := by
  obtain ⟨a,b,h,k,v,e⟩ := SparseCorners.rectangle (bounded g) h (nonzero z)
  let R := Icc a.1 b.1 ×ˢ Icc a.2 b.2
  have f : reversal x y R := by
    rintro ⟨i,j⟩
    rw [← present,e]
    by_cases d : (i,j) ∈ R
    · rw [ite_eq_left d]
      exact iff_of_true v d
    rw [ite_eq_right d]
    exact iff_of_false (by simp) d
  refine ⟨a,b,h,k,f,?_⟩
  rintro ⟨i,j⟩ t
  have r := (e i j).trans (ite_eq_left t)
  have q : a ∈ R := mem_product.mpr ⟨mem_Icc.mpr ⟨le_rfl,h⟩,mem_Icc.mpr ⟨le_rfl,k⟩⟩
  simp only [change,Prod.mk.eta] at r
  rw [ReversalEnergy.turn f t,ReversalEnergy.turn f q] at r
  linarith only [r]

end Dipolar.CornerShape
