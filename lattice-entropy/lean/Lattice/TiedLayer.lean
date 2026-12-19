module

public import Lattice.OrderBulk

/-!
# The finite contribution of a partially occupied tangent layer
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped Classical
open Lattice.SiteChange Lattice.LocalRule Lattice.EditWindows Lattice.OrderCost
open Lattice.FejerSymbol (box)
open Lattice.OrderBulk
namespace Lattice.TiedLayer

variable {d : Type*} [Fintype d] [LinearOrder d]

/-- Only membership at the threshold can be arbitrary. -/
structure Cut (B : Finset (d → ℤ)) (z : d → ℤ) (φ : (d → ℤ) →+ ℝ)
    (c : ℝ) (A : Finset (d → ℤ)) : Prop where
  inside : ∀ x ∈ A, x-z ∈ B
  full : ∀ x, x-z ∈ B → φ x < c → x ∈ A
  top : ∀ x ∈ A, φ x ≤ c

def level (φ : (d → ℤ) →+ ℝ) (c : ℝ) (A : Finset (d → ℤ)) :=
  A.filter fun x => φ x = c

/-- Every strictly lower layer is full. -/
def background (φ : (d → ℤ) →+ ℝ) (E : Finset (d → ℤ)) (x : d → ℤ) :=
  {t | φ t < 0} ∪ view x (past (key φ) E x)

def charge (γ : Set (d → ℤ) → ℝ) (φ : (d → ℤ) →+ ℝ) (E : Finset (d → ℤ)) :=
  ∑ x ∈ E, γ (background φ E x)

def frame (B : Finset (d → ℤ)) (z : d → ℤ) := B.image (fun x => z+x)

omit [LinearOrder d] in
theorem mem_frame {B : Finset (d → ℤ)} {z x : d → ℤ} :
    x ∈ frame B z ↔ x-z ∈ B := by
  rw [frame,mem_image]
  exact ⟨fun ⟨y,a,h⟩ => by rw [← h,add_sub_cancel_left];exact a,
    fun a => ⟨x-z,a,by abel⟩⟩

variable {B A : Finset (d → ℤ)} {z x : d → ℤ} {φ : (d → ℤ) →+ ℝ} {c : ℝ}

omit [Fintype d] in
theorem le_height {x y : d → ℤ} (h : key φ y < key φ x) : φ y ≤ φ x := by
  rw [key,key,Prod.Lex.toLex_lt_toLex] at h
  exact h.elim (fun a => le_of_lt a) (fun a => le_of_eq a.1)

theorem Cut.before (s : Cut B z φ c A) (p : φ x < c) :
    past (key φ) A x = past (key φ) (frame B z) x := by
  ext y
  simp only [past,mem_filter,mem_frame]
  exact ⟨fun h => ⟨s.inside y h.1,h.2⟩,
    fun h => ⟨s.full y h.1 ((le_height h.2).trans_lt p),h.2⟩⟩

theorem Cut.at_top (s : Cut B z φ c A) (p : φ x = c)
    {t : d → ℤ} (h : x-z+t ∈ B) :
    t ∈ view x (past (key φ) A x) ↔ t ∈ background φ (level φ c A) x := by
  rw [show x-z+t = x+t-z by abel] at h
  simp only [background,view,Set.mem_union,Set.mem_ofPred_eq,past,level,mem_filter]
  constructor
  · rintro ⟨a,b⟩
    have u := s.top _ a
    rcases u.eq_or_lt with e|l
    · exact Or.inr ⟨⟨a,e⟩,b⟩
    · left
      rwa [map_add,p,add_lt_iff_neg_left] at l
  · rintro (a|⟨⟨a,_⟩,b⟩)
    · have h₁ : φ (x+t) < c := by rwa [map_add,p,add_lt_iff_neg_left]
      refine ⟨s.full _ h h₁,?_⟩
      rw [key,key,Prod.Lex.toLex_lt_toLex]
      exact Or.inl (h₁.trans_eq p.symm)
    · exact ⟨a,b⟩

#print axioms Cut.at_top

end Lattice.TiedLayer
