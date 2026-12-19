module

public import Thermal.HullGas

/-!
# Classifying occupied objects at a boundary

Interior objects have their entire body in the region. A crossing
object is treated as exterior when conditioning, and is also recorded
in the description of the interior. No convexity or connectedness of
the region is used.
-/

@[expose] public section
noncomputable section
open Finset Thermal.Hulls Thermal.HullGas
namespace Thermal.HullCut

variable {I Γ : Type*} [DecidableEq I] (G : Model I Γ)

def inner (D : Finset I) (A : Finset Γ) := A.filter fun g => G.body g ⊆ D

def outer (D : Finset I) (A : Finset Γ) := A.filter fun g => ¬G.body g ⊆ D

def shared (D : Finset I) (A : Finset Γ) :=
  (outer G D A).filter fun g => (G.body g ∩ D).Nonempty

def free (D : Finset I) (O : Finset Γ) := D \ O.biUnion G.fence

def label (i : I) (A : Finset Γ) := G.covering A i

variable {G} {D : Finset I} {A O : Finset Γ} {Q : Finset I} {g : Γ} {i : I}

theorem outside (u : g ∈ outer G D A) : ¬G.body g ⊆ D := (mem_filter.mp u).2

theorem available (A : Finset Γ) (g : Γ) :
    g ∈ inner G D A ↔ g ∈ A ∧ G.body g ⊆ D := mem_filter

theorem separated (G : Model I Γ) (D : Finset I) (A : Finset Γ) :
    Disjoint (outer G D A) (inner G D A) :=
  disjoint_left.mpr fun _ h b => outside h (mem_filter.mp b).2

theorem parts [DecidableEq Γ] (G : Model I Γ) (D : Finset I) (A : Finset Γ) :
    outer G D A ∪ inner G D A = A := by
  ext g
  simp only [outer,inner,mem_union,mem_filter]
  tauto

theorem exterior (l : G.legal Q A) : G.legal Q (outer G D A) :=
  Model.reduce l (filter_subset ..)

theorem inside (l : G.legal Q A) :
    G.legal (free G D (outer G D A)) (inner G D A) := by
  refine ⟨?_,(Model.reduce l (filter_subset ..)).2⟩
  intro k b j w
  obtain ⟨c,r⟩ := mem_filter.mp b
  refine mem_sdiff.mpr ⟨r w,?_⟩
  intro t
  obtain ⟨g,a,h⟩ := mem_biUnion.mp t
  have n : g ≠ k := by rintro rfl; exact outside a r
  exact disjoint_left.mp (l.2 g (mem_filter.mp a).1 k c n) w h

theorem subset (G : Model I Γ) (D : Finset I) (A : Finset Γ) : free G D A ⊆ D :=
  sdiff_subset

theorem interior (l : G.legal Q A) : G.legal D (inner G D A) :=
  Model.grow (inside l) (subset ..)

theorem empty_edge (h : G.legal (free G D O) A) (u : g ∈ O) {k : Γ} (v : k ∈ A) :
    Disjoint (G.body k) (G.fence g) :=
  disjoint_left.mpr fun _ a b => (mem_sdiff.mp (h.1 k v a)).2 (mem_biUnion.mpr ⟨g,u,b⟩)

variable [DecidableEq Γ]

theorem insert (s : D ⊆ Q) (e : G.legal Q O) (h : G.legal (free G D O) A) :
    G.legal Q (O ∪ A) := by
  constructor
  · intro k b
    exact (mem_union.mp b).elim (e.1 k) fun v => (h.1 k v).trans ((subset ..).trans s)
  · intro k b g c n
    rcases mem_union.mp b with a|a <;> rcases mem_union.mp c with d|d
    · exact e.2 k a g d n
    · exact empty_edge h a d
    · exact (G.symm _ _).mp (empty_edge h d a)
    · exact h.2 k a g d n

theorem unpack (v : ∀ g ∈ O, ¬G.body g ⊆ D) (h : G.legal (free G D O) A) :
    outer G D (O ∪ A) = O ∧ inner G D (O ∪ A) = A := by
  have t (g) (b : g ∈ A) : G.body g ⊆ D := (h.1 g b).trans (subset ..)
  constructor <;> ext g <;> simp only [inner,outer,mem_filter,mem_union]
  · exact ⟨fun a => a.1.resolve_right (fun b => a.2 (t _ b)),fun b => ⟨Or.inl b,v _ b⟩⟩
  · exact ⟨fun a => a.1.resolve_left (fun b => v _ b a.2),fun b => ⟨Or.inr b,t _ b⟩⟩

omit [DecidableEq Γ] in
theorem reads (m : i ∈ D) (A : Finset Γ) (v : g ∈ G.covering A i) :
    g ∈ inner G D A ∨ g ∈ shared G D A := by
  obtain ⟨b,x⟩ := mem_filter.mp v
  by_cases q : G.body g ⊆ D
  · exact Or.inl (mem_filter.mpr ⟨b,q⟩)
  · exact Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨b,q⟩,i,mem_inter.mpr ⟨x,m⟩⟩)

omit [DecidableEq Γ] in
theorem agree {B : Finset Γ} (a : inner G D A = inner G D B)
    (b : shared G D A = shared G D B) (m : i ∈ D) :
    label G i A = label G i B := by
  have t (C E : Finset Γ) (r : inner G D C = inner G D E)
      (s : shared G D C = shared G D E) : label G i C ⊆ label G i E := by
    intro k h
    refine mem_filter.mpr ⟨?_,(mem_filter.mp h).2⟩
    have p := reads m C h
    rw [r,s] at p
    exact p.elim (fun q => (mem_filter.mp q).1) (fun q => (mem_filter.mp (mem_filter.mp q).1).1)
  exact Subset.antisymm (t A B a b) (t B A a.symm b.symm)

omit [DecidableEq Γ] in
theorem detects {B : Finset Γ} (l : G.legal Q A) (r : G.legal Q B) :
    (∀ i ∈ Q \ D, label G i A = label G i B) ↔ outer G D A = outer G D B := by
  have f (C E : Finset Γ) (u : G.legal Q C)
      (e : ∀ i ∈ Q \ D, label G i C = label G i E) : outer G D C ⊆ outer G D E := by
    intro k b
    obtain ⟨p,q⟩ := mem_filter.mp b
    obtain ⟨j,m,n⟩ := not_subset.mp q
    have t : k ∈ label G j C := mem_filter.mpr ⟨p,m⟩
    rw [e j (mem_sdiff.mpr ⟨u.1 _ p m,n⟩)] at t
    exact mem_filter.mpr ⟨(mem_filter.mp t).1,q⟩
  constructor
  · intro h
    exact Subset.antisymm (f A B l h) (f B A r (fun j e => (h j e).symm))
  · intro h i m
    have y (C : Finset Γ) : label G i (outer G D C) = label G i C := by
      ext k
      simp only [label,Model.covering,outer,mem_filter]
      exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e =>
        ⟨⟨e.1,fun z => (mem_sdiff.mp m).2 (z e.2)⟩,e.2⟩⟩
    rw [← y A,← y B,h]

end Thermal.HullCut
