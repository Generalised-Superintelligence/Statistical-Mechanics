module

public import Thermal.PeriodCode

/-!
# Counting failed windows in a finite region

Only centers whose whole test lies inside the volume are used. This
keeps the measured observable independent of the exterior chosen for
the deterministic comparison.
-/

@[expose] public section
noncomputable section
open Finset Thermal.Specification Thermal.SquareSignal Thermal.Patterns

namespace Thermal.WindowTest

open scoped Classical

def failed (P : State → Prop) (S : Finset Plane) (i : Plane) (x : State) : ℝ :=
  if i ∈ defects P S x then 1 else 0

def number (P : State → Prop) (S B : Finset Plane) (x : State) :=
  ∑ i ∈ B, failed P S i x

def Covers (A B S : Finset Plane) := ∀ i ∈ B, ∀ a ∈ S, a+i ∈ A

def enlarge (n : ℕ) (S : Finset Plane) := insert 0 (insert (-(n • east)) S)

variable {n : ℕ} {A B S T : Finset Plane} {P : State → Prop} {x y : State} {i : Plane}

theorem transfer (l : S ⊆ T) (eq : ∀ a ∈ S, y (a+i) = x (a+i))
    (h : i ∈ defects P S x) : i ∈ defects P T y := by
  intro q hq
  obtain ⟨a,h₁,h₂⟩ := h q hq
  exact ⟨a,l h₁,by rwa [eq _ h₁]⟩

theorem local_eq (eq : ∀ a ∈ S, y (a+i) = x (a+i)) :
    failed P S i y = failed P S i x := by
  have e : i ∈ defects P S y ↔ i ∈ defects P S x :=
    ⟨transfer (Subset.refl S) (fun a ha => (eq a ha).symm),transfer (Subset.refl S) eq⟩
  simp only [failed,e]

theorem continuous (P : State → Prop) (S : Finset Plane) (i : Plane) :
    Continuous (failed P S i) := by
  let f (x : State) (a : S) := x (a.val+i)
  let g (z : Config S) (j : Plane) := if h : j-i ∈ S then z ⟨_,h⟩ else false
  have a : Continuous f := continuous_pi fun a => continuous_apply _
  have b : Continuous (fun z => failed P S i (g z)) := continuous_of_discreteTopology
  apply (b.comp a).congr
  intro x
  exact local_eq (fun j hj => by simp [g,f,hj])

theorem continuous_number (P : State → Prop) (S B : Finset Plane) :
    Continuous (number P S B) := continuous_finsetSum _ fun i _ => continuous P S i

theorem equal (P : State → Prop) (S B : Finset Plane) (x : State) :
    number P S B x = ((B.filter fun i => i ∈ defects P S x).card : ℝ) := by
  simp [number,failed]

theorem bound (l : S ⊆ T) (c : Covers A B S) (b q : State) (w : Config A)
    (f : (defects P T (patch A q w)).Finite) :
    number P S B (patch A b w) ≤ ((defects P T (patch A q w)).ncard : ℝ) := by
  have sub : (↑(B.filter fun i => i ∈ defects P S (patch A b w)) : Set Plane) ⊆
      defects P T (patch A q w) := by
    intro j h
    obtain ⟨hj,hd⟩ := mem_filter.mp h
    exact transfer l (fun a ha => by simp [patch,c j hj a ha]) hd
  have t := Set.ncard_le_ncard sub f
  rw [Set.ncard_coe_finset] at t
  rw [equal]
  exact_mod_cast t

theorem contains (n : ℕ) (S : Finset Plane) : S ⊆ enlarge n S :=
  fun _ h => mem_insert_of_mem (mem_insert_of_mem h)

end Thermal.WindowTest
