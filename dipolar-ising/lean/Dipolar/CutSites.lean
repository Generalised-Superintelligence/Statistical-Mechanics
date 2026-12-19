module

public import Dipolar.RegionShift
public import Thermal.CrossingPrice

/-!
# Locating every crossing at the edge of a set

Bodies are connected by horizontal, vertical and diagonal steps.
A fence can extend one such step beyond its body. These conditions
control the free region left by conditioning on exterior objects.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.EdgeBoundary
open Thermal.Hulls Thermal.HullCut Thermal.CrossingPrice
namespace Dipolar.CutSites

def moves : Finset Site :=
  (Icc (-1 : ℤ) 1) ×ˢ (Icc (-1 : ℤ) 1)

def rim (D : Finset Site) := moves.biUnion (exits D)

def adjacent (S : Finset Site) (i j : Site) :=
  i ∈ S ∧ j ∈ S ∧ j-i ∈ moves

def joins (S : Finset Site) :=
  ∀ i ∈ S, ∀ j ∈ S, Relation.ReflTransGen (adjacent S) i j

variable {D U S : Finset Site}

theorem near {i j : Site} (u : i ∈ D) (v : j ∉ D) (w : j-i ∈ moves) : i ∈ rim D :=
  mem_biUnion.mpr ⟨_,w,mem_filter.mpr ⟨u,by rw [add_comm,sub_add_cancel]; exact v⟩⟩

theorem length {a : Site} (u : a ∈ moves) : LatticeDecay.size a ≤ 2 := by
  simp only [moves,mem_product,mem_Icc] at u
  unfold LatticeDecay.size
  omega

theorem count (D : Finset Site) : (rim D).card ≤ 18 * perimeter D := by
  refine (card_biUnion_le ..).trans ?_
  have e := sum_le_sum (s := moves) fun a b =>
    (EdgeBoundary.count D a).trans (Nat.mul_le_mul_right _ (length b))
  rw [sum_const,smul_eq_mul,show moves.card = 9 by decide] at e
  exact e.trans (by omega)

theorem leave {i j : Site} (l : Relation.ReflTransGen (adjacent S) i j)
    (u : i ∈ D) (v : j ∉ D) : ∃ k ∈ rim D, k ∈ S := by
  induction l with
  | refl => exact (v u).elim
  | @tail y z path e ih =>
    by_cases p : y ∈ D
    · exact ⟨y,near p v e.2.2,e.1⟩
    · exact ih p

theorem exposed (s : U ⊆ D) (a : Site) :
    (exits U a).card ≤ (exits D a).card + (D \ U).card := by
  let T := exits U a \ exits D a
  have b : T.card ≤ (D \ U).card := by
    apply card_le_card_of_injOn (fun i => i+a) _ (add_left_injective a).injOn
    intro i t
    obtain ⟨r,q⟩ := mem_sdiff.mp t
    obtain ⟨u,v⟩ := mem_filter.mp r
    exact mem_sdiff.mpr ⟨by by_contra e; exact q (mem_filter.mpr ⟨s u,e⟩),v⟩
  have m : exits U a ⊆ exits D a ∪ T := by
    intro i t
    by_cases q : i ∈ exits D a
    · exact mem_union_left _ q
    · exact mem_union_right _ (mem_sdiff.mpr ⟨t,q⟩)
  exact (card_le_card m).trans ((card_union_le ..).trans (Nat.add_le_add_left b _))

theorem boundary (s : U ⊆ D) : perimeter U ≤ perimeter D + 4*(D \ U).card := by
  unfold perimeter
  have h := exposed s
  have a := h (PeriodPath.east 1)
  have b := h (-PeriodPath.east 1)
  have c := h (PeriodPath.north 1)
  have d := h (-PeriodPath.north 1)
  omega

variable {Γ : Type*} {G : Model Site Γ}

structure Local (G : Model Site Γ) : Prop where
  connected : ∀ g, joins (G.body g)
  close : ∀ g i, i ∈ G.fence g → ∃ j ∈ G.body g, j-i ∈ moves

theorem hits_all (u : Local G) (D : Finset Site) : hits G D (rim D) := by
  intro g p
  obtain ⟨i,b⟩ := p.2
  obtain ⟨x,y⟩ := mem_inter.mp b
  obtain ⟨j,w,v⟩ := not_subset.mp p.1
  exact leave (u.connected g i x j w) y v

theorem blocked (u : Local G) (D : Finset Site) (A : Finset Γ) :
    (D \ free G D (outer G D A)).card ≤
      (rim D).card + ∑ g ∈ shared G D A, (G.fence g).card := by
  have s : D \ free G D (outer G D A) ⊆ rim D ∪ (shared G D A).biUnion G.fence := by
    intro i b
    obtain ⟨x,v⟩ := mem_sdiff.mp b
    have m : i ∈ (outer G D A).biUnion G.fence :=
      by by_contra r; exact v (mem_sdiff.mpr ⟨x,r⟩)
    obtain ⟨g,q,h⟩ := mem_biUnion.mp m
    obtain ⟨j,w,c⟩ := u.close g i h
    by_cases z : j ∈ D
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨g,mem_filter.mpr ⟨q,j,mem_inter.mpr ⟨w,z⟩⟩,h⟩)
    · exact mem_union_left _ (near x z c)
  exact (card_le_card s).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_biUnion_le ..) _))

end Dipolar.CutSites
