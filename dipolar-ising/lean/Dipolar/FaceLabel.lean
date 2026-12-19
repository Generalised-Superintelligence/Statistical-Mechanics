module

public import Dipolar.GridPath

/-!
# The label on either bank of an interface

Give each cell next to a connected support its own label. Suppose
neighboring such cells agree. Encode a label by a real test and
charge it when crossing out of the support, with opposite sign on
entering. Every elementary triangle has zero circulation. Its
potential is constant on the support and on each complementary
component, which determines the boundary label on that component.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.GridPotential Dipolar.GridPath

namespace Dipolar.FaceLabel

def bank (S : Finset Site) (x : Site) := x ∉ S ∧ ∃ y ∈ S, close y x

def coherent {Λ : Type*} (S : Finset Site) (l : Site → Λ) :=
  ∀ x y, bank S x → bank S y → close x y → l x = l y

def charge (S : Finset Site) (f : Site → ℝ) (a b : Site) :=
  if a ∈ S then (if b ∈ S then 0 else f b)
  else (if b ∈ S then -f a else 0)

variable {S : Finset Site} {f : Site → ℝ} {a b : Site}

theorem circulation (c : coherent S f) : closed (charge S f) := by
  intro x y z u v w
  by_cases i : x ∈ S <;> by_cases j : y ∈ S <;> by_cases k : z ∈ S <;>
    simp [charge,i,j,k]
  · exact c y z ⟨j,x,i,u⟩ ⟨k,x,i,w⟩ v
  · have e := c x z ⟨i,y,j,swap u⟩ ⟨k,y,j,v⟩ w
    rw [e,neg_add_cancel]
  · exact (c x y ⟨i,z,k,swap w⟩ ⟨j,z,k,swap v⟩ u).symm

theorem on_support (c : coherent S f) (e : path S a b) :
    value (charge S f) a = value (charge S f) b :=
  Link.const e fun x y i j h => (sub_eq_zero.mp ((difference (circulation c) h).trans
    (by simp [charge,i,j]))).symm

theorem off_support (c : coherent S f) (e : around S a b) :
    value (charge S f) a = value (charge S f) b :=
  Link.const e fun x y i j h => (sub_eq_zero.mp ((difference (circulation c) h).trans
    (by simp [charge,i,j]))).symm

theorem test (c : coherent S f) (u : connected S) (x : bank S a) (y : bank S b)
    (p : around S a b) : f a = f b := by
  obtain ⟨i,j,g,h⟩ := x
  obtain ⟨k,l,r,t⟩ := y
  have m := difference (circulation c) h
  have n := difference (circulation c) t
  simp only [charge,g,i,↓reduceIte,on_support c (u _ g _ r),off_support c p] at m
  simp only [charge,r,k,↓reduceIte] at n
  exact m.symm.trans n

theorem unique {Λ : Type*} {l : Site → Λ} (c : coherent S l) (u : connected S)
    (x : bank S a) (y : bank S b) (p : around S a b) : l a = l b := by
  classical
  let f (v : Site) : ℝ := if l a = l v then 1 else 0
  have h : coherent S f := by
    intro i j s t k
    unfold f
    rw [c i j s t k]
  have r := test h u x y p
  by_contra e
  simp [f,e] at r

end Dipolar.FaceLabel
