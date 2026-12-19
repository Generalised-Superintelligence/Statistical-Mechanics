module

public import Dipolar.GridParts

/-!
# The domains inside one contour

The holes are the components of the body minus the support. Removing
a one-cell collar leaves the admissible domains. Their total area fits
in the body and their total perimeter is linear in the support size.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.GridPotential Dipolar.GridPath
open Dipolar.FaceLabel Dipolar.GridOutside Dipolar.HullNesting Dipolar.GridParts
open Dipolar.EdgeBoundary
open Dipolar.PeriodPath (east north)

namespace Dipolar.GridHoles

def fence (S : Finset Site) := S.biUnion (fun a => CutSites.moves.image (a+·))
def holes (S : Finset Site) := parts (fill S \ S)
def room (S H : Finset Site) := H \ fence S

variable {S T H J : Finset Site} {a b : Site}

theorem near : a ∈ fence S ↔ ∃ b ∈ S, close b a := by
  rw [fence,mem_biUnion]
  refine exists_congr fun b => and_congr_right fun _ => ?_
  rw [mem_image]
  exact ⟨by rintro ⟨x,u,rfl⟩; simpa [close] using u,fun p =>
    ⟨a-b,p,by abel⟩⟩

theorem covered (S : Finset Site) : S ⊆ fence S :=
  fun x h => near.mpr ⟨x,h,self _⟩

theorem size (S : Finset Site) : (fence S).card ≤ 9*S.card := by
  refine (card_biUnion_le ..).trans ((sum_le_sum (g := fun _ => 9) (fun x _ =>
    card_image_le.trans (show CutSites.moves.card ≤ 9 by decide))).trans ?_)
  simp [mul_comm]

theorem inner (h : H ∈ holes S) (p : a ∈ H) : a ∈ fill S ∧ a ∉ S :=
  mem_sdiff.mp ((component.mp h).2.2.1 p)

theorem member (h : H ∈ holes S) (p : a ∈ H) (q : around S a b) : b ∈ H := by
  have u : path (fill S \ S) a b := by
    have x := (inner h p).1
    clear p
    induction q with
    | here y => exact .here (mem_sdiff.mpr ⟨x,y⟩)
    | next l v k ih => exact Link.next ih v (mem_sdiff.mpr ⟨stay (l.next v k) x,k⟩)
  rw [← recover (component.mp h) p]
  exact cell.mpr u

theorem across (h : H ∈ holes S) (p : a ∈ H) (q : b ∈ H) : around S a b :=
  Link.widen ((component.mp h).2.1 _ p _ q) fun _ r => (inner h r).2

theorem side (h : H ∈ holes S) (p : a ∈ H) (q : b ∉ H) (v : close a b) : b ∈ S := by
  by_contra e
  exact q (member h p ((Link.here (inner h p).2).next v e))

theorem touches (s : S.Nonempty) (h : H ∈ holes S) : ∃ i ∈ H, bank S i := by
  obtain ⟨x,p⟩ := (component.mp h).1
  obtain ⟨i,e,b⟩ := entrance s (inner h p).2
  exact ⟨i,member h p e,b⟩

theorem project (t : T.Nonempty) (c : connected T) (i : T ⊆ fill S) (g : apart T S) :
    ∃ H ∈ holes S, T ⊆ room S H := by
  obtain ⟨x,d⟩ := t
  obtain ⟨H,h,p⟩ := GridParts.covered (mem_sdiff.mpr ⟨i d,disjoint_left.mp g.disjoint d⟩)
  refine ⟨H,h,fun y e => mem_sdiff.mpr ⟨member h p (pass g.disjoint c d e),fun z => ?_⟩⟩
  obtain ⟨b,u,v⟩ := near.mp z
  exact g.symm _ u _ e v

theorem room_size (s : S.Nonempty) (h : H ∈ holes S) : (room S H).card < (fill S).card := by
  obtain ⟨i,x⟩ := s
  refine card_lt_card ⟨fun _ y => (inner h (mem_sdiff.mp y).1).1,fun y => ?_⟩
  exact (mem_sdiff.mp (y (contains S x))).2 (covered S x)

theorem total_area (S : Finset Site) :
    ∑ H ∈ holes S, (room S H).card ≤ (fill S).card := by
  rw [← card_biUnion]
  · exact card_le_card fun x e => by
      obtain ⟨H,h,p⟩ := mem_biUnion.mp e
      exact (inner h (mem_sdiff.mp p).1).1
  · intro H h J j n
    exact (separated h j n).disjoint.mono sdiff_subset sdiff_subset

theorem fence_edge (h : H ∈ holes S) (p : a ∈ room S H)
    (q : b ∉ room S H) (v : close a b) : b ∈ fence S := by
  by_contra k
  exact k (covered S (side h (mem_sdiff.mp p).1 (fun e => q (mem_sdiff.mpr ⟨e,k⟩)) v))

theorem cost (S : Finset Site) {d : Site} (p : d ∈ CutSites.moves) :
    ∑ H ∈ holes S, (exits (room S H) d).card ≤ (fence S).card := by
  rw [← card_biUnion]
  · apply card_le_card_of_injOn (fun a => a+d) _ (add_left_injective d).injOn
    intro i x
    obtain ⟨H,h,e⟩ := mem_biUnion.mp x
    obtain ⟨a,b⟩ := mem_filter.mp e
    exact fence_edge h a b (by simpa [close] using p)
  · intro H h J j e
    exact (separated h j e).disjoint.mono ((filter_subset ..).trans sdiff_subset)
      ((filter_subset ..).trans sdiff_subset)

theorem shell (S : Finset Site) {d : Site} (p : d ∈ CutSites.moves) :
    (exits (fill S) d).card ≤ S.card :=
  card_le_card fun i e => leaves (mem_filter.mp e).1 (mem_filter.mp e).2 (by simpa [close] using p)

theorem total_perimeter (S : Finset Site) :
    perimeter (fill S) + ∑ H ∈ holes S, perimeter (room S H) ≤ 40*S.card := by
  simp only [perimeter,sum_add_distrib]
  have u : east 1 ∈ CutSites.moves := by decide
  have v : -east 1 ∈ CutSites.moves := by decide
  have w : north 1 ∈ CutSites.moves := by decide
  have z : -north 1 ∈ CutSites.moves := by decide
  have a := size S
  have b := cost S u
  have c := cost S v
  have d := cost S w
  have e := cost S z
  have f := shell S u
  have g := shell S v
  have h := shell S w
  have j := shell S z
  omega

end Dipolar.GridHoles
