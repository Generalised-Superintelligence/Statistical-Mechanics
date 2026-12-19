module

public import Dipolar.HullNesting

/-!
# Components of a finite set of bad cells
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.GridPotential Dipolar.GridPath
open Dipolar.GridOutside Dipolar.HullNesting
open scoped Classical

namespace Dipolar.GridParts

def part (D : Finset Site) (x : Site) := D.filter (path D x)
def parts (D : Finset Site) := D.image (part D)
def broken (D S : Finset Site) :=
  S.Nonempty ∧ connected S ∧ S ⊆ D ∧ ∀ i ∈ S, ∀ j ∈ D, close i j → j ∈ S

variable {D S T : Finset Site} {a b : Site}

theorem cell : b ∈ part D a ↔ path D a b :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.right,h⟩⟩

theorem start (u : a ∈ D) : a ∈ part D a := cell.mpr (.here u)
theorem subset (D : Finset Site) (a : Site) : part D a ⊆ D := filter_subset ..
theorem same (u : b ∈ part D a) : part D a = part D b := by
  have p := cell.mp u
  ext x
  rw [cell,cell]
  exact ⟨fun h => p.back.join h,fun h => p.join h⟩

theorem collect (u : b ∈ part D a) : path (part D a) a b := by
  have p := cell.mp u
  clear u
  induction p with
  | here h => exact .here (start h)
  | next y h k ih => exact Link.next ih h (cell.mpr (y.next h k))

theorem canonical (u : a ∈ D) : broken D (part D a) := by
  refine ⟨⟨a,start u⟩,fun i x j y => (collect x).back.join (collect y),
    subset ..,fun i x j y h => cell.mpr ((cell.mp x).next h y)⟩

theorem recover (u : broken D S) (x : a ∈ S) : part D a = S := by
  ext b
  rw [cell]
  exact ⟨fun k => Link.spread k (Q := fun i => i ∈ S) x
    (fun i j _ y h z => u.2.2.2 i z j y h),
    fun k => Link.widen (u.2.1 _ x _ k) fun _ y => u.2.2.1 y⟩

theorem component : S ∈ parts D ↔ broken D S := by
  rw [parts,mem_image]
  constructor
  · rintro ⟨a,h,rfl⟩
    exact canonical h
  · intro k
    obtain ⟨a,u⟩ := k.1
    exact ⟨a,k.2.2.1 u,recover k u⟩

theorem covered (u : a ∈ D) : ∃ S ∈ parts D, a ∈ S :=
  ⟨part D a,component.mpr (canonical u),start u⟩

theorem unique (s : S ∈ parts D) (t : T ∈ parts D) (x : a ∈ S) (y : a ∈ T) :
    S = T := (recover (component.mp s) x).symm.trans (recover (component.mp t) y)

theorem separated (s : S ∈ parts D) (t : T ∈ parts D) (n : S ≠ T) :
    apart S T := fun _ x j y h =>
  n (unique s t ((component.mp s).2.2.2 _ x j ((component.mp t).2.2.1 y) h) y)

theorem parts_sum (D : Finset Site) : (parts D).biUnion id = D := by
  ext i
  rw [mem_biUnion]
  exact ⟨by rintro ⟨S,s,x⟩; exact (component.mp s).2.2.1 x,covered⟩

def tops (D : Finset Site) :=
  (parts D).filter fun S => ∀ T ∈ parts D, fill S ⊆ fill T → T = S

theorem top : S ∈ tops D ↔ S ∈ parts D ∧ ∀ T ∈ parts D, fill S ⊆ fill T → T = S :=
  mem_filter

theorem parent (s : S ∈ parts D) : ∃ T ∈ tops D, fill S ⊆ fill T := by
  let E := (parts D).filter fun T => fill S ⊆ fill T
  obtain ⟨T,u,g⟩ := exists_max_image E (fun T => (fill T).card)
    ⟨S,mem_filter.mpr ⟨s,Subset.refl _⟩⟩
  obtain ⟨t,x⟩ := mem_filter.mp u
  refine ⟨T,top.mpr ⟨t,fun U v h => ?_⟩,x⟩
  by_contra j
  have r := eq_of_subset_of_card_le h (g _ (mem_filter.mpr ⟨v,x.trans h⟩))
  have e := separated v t j
  have k := (component.mp v).1
  have d : U ⊆ fill T := r.symm ▸ contains U
  have l := asymmetric k e.disjoint d (component.mp t).2.1
  obtain ⟨i,b⟩ := (component.mp t).1
  exact disjoint_left.mp l b (r ▸ contains T b)

theorem shelter (u : a ∈ D) : ∃ T ∈ tops D, a ∈ fill T := by
  obtain ⟨S,s,x⟩ := covered u
  obtain ⟨T,t,h⟩ := parent s
  exact ⟨T,t,h (contains S x)⟩

theorem isolated (s : S ∈ tops D) (t : T ∈ tops D) (e : S ≠ T) :
    apart (fill S) (fill T) := by
  obtain ⟨p,x⟩ := top.mp s
  obtain ⟨q,y⟩ := top.mp t
  have u := component.mp p
  have v := component.mp q
  rcases alternative u.1 v.1 u.2.1 v.2.1 (separated p q e) with h|h|h
  · exact (e (x T q h.1).symm).elim
  · exact (e (y S p h.1)).elim
  · exact h

end Dipolar.GridParts
