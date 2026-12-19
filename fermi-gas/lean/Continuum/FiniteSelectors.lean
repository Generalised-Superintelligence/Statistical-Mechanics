module

public import Continuum.SeparatingDirections

/-!
# A common finite family of switches for all separated pairs of sets
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.Band (Window Dom)
open Continuum.Multipliers (Acts)
open Continuum.BoundaryControl (Controls)
open scoped Classical
open Continuum.SwitchFunctions (Good)
namespace Continuum.FiniteSelectors

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D : Window E} {q : ℝ} {f g : E → ℝ}

section Basic
omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def conjunction (s : Finset (E → ℝ)) (x : E) := ∏ f ∈ s, f x

def selector (t : Finset (Finset (E → ℝ))) (x : E) := 1 - ∏ s ∈ t, (1-conjunction s x)

def row (s : Finset (E → ℝ)) (x : E) := s.filter fun f => f x = 1

theorem row_active (s : Finset (E → ℝ)) (x : E) : conjunction (row s x) x = 1 :=
  Finset.prod_eq_one fun _ l => (Finset.mem_filter.mp l).2

theorem row_inactive (s : Finset (E → ℝ)) (x y : E)
    (k : ∃ f ∈ s, f x = 1 ∧ f y = 0) : conjunction (row s x) y = 0 := by
  obtain ⟨f,g,h,e⟩ := k
  exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨g,h⟩) e

theorem assemble (s : Finset (E → ℝ)) (X Y : Set E)
    (h : ∀ x ∈ X, ∀ y ∈ Y, ∃ f ∈ s, f x = 1 ∧ f y = 0) :
    ∃ t ∈ s.powerset.powerset, (∀ x ∈ X, selector t x = 1) ∧ (∀ y ∈ Y, selector t y = 0) := by
  let t := s.powerset.filter fun r => ∃ x ∈ X, row s x = r
  refine ⟨t,Finset.mem_powerset.mpr (Finset.filter_subset ..),?_,?_⟩
  · intro x k
    have m : row s x ∈ t := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset ..),x,k,rfl⟩
    rw [selector,Finset.prod_eq_zero m (show 1-conjunction (row s x) x = 0 by rw [row_active,sub_self]),
      sub_zero]
  intro y k
  have z (r : Finset (E → ℝ)) (l : r ∈ t) : 1 - conjunction r y = 1 := by
    obtain ⟨x,u,rfl⟩ := (Finset.mem_filter.mp l).2
    rw [row_inactive s x y (h _ u _ k),sub_zero]
  rw [selector,Finset.prod_eq_one z,sub_self]

end Basic

theorem library (D : Window E) (p : 0 < q) (r : q < 1) {δ : ℝ} (d : 0 < δ) :
    ∃ s : Finset (E → ℝ), (∀ f ∈ s, Good D q f) ∧
      ∀ X ⊆ D.region, ∀ Y ⊆ D.region, (∀ x ∈ X, ∀ y ∈ Y, δ ≤ dist x y) →
      ∃ f ∈ s, (∀ x ∈ X, f x = 1) ∧ (∀ y ∈ Y, f y = 0) := by
  obtain ⟨s,g,h⟩ := SeparatingDirections.cover D p r d
  refine ⟨s.powerset.powerset.image selector,?_,?_⟩
  · intro f k
    obtain ⟨t,l,rfl⟩ := Finset.mem_image.mp k
    refine SwitchFunctions.join t (a := conjunction) ?_
    intro v u
    have j : v ⊆ s := Finset.mem_powerset.mp ((Finset.mem_powerset.mp l) u)
    exact SwitchFunctions.finite v (a := id) (fun i w => g i (j w))
  intro X v Y u k
  obtain ⟨t,a,b,c⟩ := assemble s X Y fun x i y j => h _ (v i) _ (u j) (k x i y j)
  exact ⟨selector t,Finset.mem_image_of_mem _ a,b,c⟩

end Continuum.FiniteSelectors
