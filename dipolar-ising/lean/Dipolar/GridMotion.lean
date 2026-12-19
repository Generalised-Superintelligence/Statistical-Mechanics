module

public import Dipolar.Enclosed

/-!
# The filled body depends only on the adjacency graph

Although the definition uses escape to the right, any automorphism
of the neighbor graph transports filled bodies. A path escaping one
finite set can reach outside the preimage of any other finite set.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.GridPotential Dipolar.GridPath
open Dipolar.GridOutside Dipolar.GridParts Dipolar.Enclosed
open scoped Classical

namespace Dipolar.GridMotion

def maps (e : Equiv.Perm Site) := ∀ i j, close (e i) (e j) ↔ close i j
def carry (e : Equiv.Perm Site) (D : Finset Site) := D.map e.toEmbedding

variable (e : Equiv.Perm Site) {S D U : Finset Site} {x y : Site} {n : ℕ}

theorem mem : e x ∈ carry e S ↔ x ∈ S := mem_map' e.toEmbedding

theorem inverse (S : Finset Site) : carry e.symm (carry e S) = S := by
  ext i
  have h : e.symm (e i) ∈ carry e.symm (carry e S) ↔ e i ∈ carry e S := mem _
  simpa only [Equiv.symm_apply_apply,mem] using h

theorem count (S : Finset Site) : (carry e S).card = S.card := card_map _

theorem back {i : Site} (v : i ∈ carry e S) : e.symm i ∈ S := by
  rw [← mem e,Equiv.apply_symm_apply]
  exact v

theorem subset (c : S ⊆ D) : carry e S ⊆ carry e D := by
  intro i b
  obtain ⟨x,rfl⟩ := e.surjective i
  exact (mem _).mpr (c ((mem _).mp b))

variable {e} (a : maps e)
include a

theorem sym : maps e.symm := by
  intro i j
  rw [← a,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem transport {P Q : Site → Prop} (t : ∀ i, P i → Q (e i)) (l : Link P x y) :
    Link Q (e x) (e y) := by
  induction l with
  | here h => exact .here (t _ h)
  | next _ g h ih => exact ih.next ((a ..).mpr g) (t _ h)

theorem escape (h : beyond S x) : beyond (carry e S) (e x) := by
  obtain ⟨r,l⟩ := high (carry e.symm (fill (carry e S)))
  obtain ⟨y,p,v⟩ := h r
  have z : e y ∉ fill (carry e S) := by
    intro w
    have t := l (e.symm (e y)) ((mem e.symm).mpr w)
    rw [Equiv.symm_apply_apply] at t
    exact v.asymm t.1
  exact follow (transport a (fun _ => mt (mem e).mp) p) (outside.mp z)

theorem body (S : Finset Site) : fill (carry e S) = carry e (fill S) := by
  ext i
  obtain ⟨x,rfl⟩ := e.surjective i
  rw [mem,GridOutside.mem,GridOutside.mem]
  refine not_congr ⟨fun v => ?_,escape a⟩
  simpa only [inverse,Equiv.symm_apply_apply] using escape (sym a) v

theorem part_image (c : S ∈ parts D) : carry e S ∈ parts (carry e D) := by
  obtain ⟨⟨i,t⟩,u,j,v⟩ := component.mp c
  refine component.mpr ⟨⟨_,(mem e).mpr t⟩,?_,subset e j,?_⟩
  · intro x r y s
    obtain ⟨b,rfl⟩ := e.surjective x
    obtain ⟨d,rfl⟩ := e.surjective y
    exact transport a (fun _ => (mem e).mpr) (u _ ((mem e).mp r) _ ((mem e).mp s))
  · intro x r y s l
    obtain ⟨b,rfl⟩ := e.surjective x
    obtain ⟨d,rfl⟩ := e.surjective y
    exact (mem e).mpr (v _ ((mem e).mp r) _ ((mem e).mp s) ((a ..).mp l))

theorem budget (v : fits D U n) : fits (carry e D) (carry e U) n := by
  intro T c
  have h := part_image (sym a) c
  rw [inverse] at h
  obtain ⟨k,d⟩ := v _ h
  rw [body (sym a)] at k d
  rw [count] at d
  have r := subset e k
  rw [show carry e (carry e.symm (fill T)) = fill T from inverse e.symm _] at r
  exact ⟨r,d⟩

end Dipolar.GridMotion
