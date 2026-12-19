module

public import Dipolar.Enclosed

/-!
# Reassembling separated bodies

The defect components in the combined configuration are exactly
the components in its individual bodies. Each body keeps its
outermost support, so the encoding can be inverted by restriction.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.GridPotential Dipolar.GridPath Dipolar.GridOutside
open Dipolar.HullNesting Dipolar.GridParts Dipolar.GridHoles Dipolar.FaceLabel
open Dipolar.CellLabels Dipolar.SingleBody Dipolar.Enclosed
open scoped Classical
namespace Dipolar.GridAssembly

variable {A Λ Γ : Type*} (M : CellLabels.System A Λ)

def glue (L : Finset Γ) (B : Γ → Finset Site) (X : Γ → Site → A) (q : Λ) (i : Site) :=
  if h : ∃ g ∈ L, i ∈ B g then X h.choose i else M.pure q i

def separated (L : Finset Γ) (B : Γ → Finset Site) :=
  ∀ g ∈ L, ∀ k ∈ L, g ≠ k → apart (B g) (B k)

variable {M} {L : Finset Γ} {B S D : Γ → Finset Site} {X : Γ → Site → A}
variable {q : Λ} {g k : Γ} {i j : Site} {T U : Finset Site}

theorem same (u : separated L B) (a : g ∈ L) (b : k ∈ L) (x : i ∈ B g) (y : j ∈ B k)
    (h : close i j) : g = k := Classical.byContradiction fun d => u _ a _ b d i x j y h

theorem agree (u : separated L B) (a : g ∈ L) (x : i ∈ B g) :
    glue M L B X q i = X g i := by
  have h : ∃ k ∈ L, i ∈ B k := ⟨g,a,x⟩
  have w : h.choose = g := same u h.choose_spec.1 a h.choose_spec.2 x (self i)
  simp only [glue,h,↓reduceDIte,w]

theorem empty (a : ∀ g ∈ L, i ∉ B g) : glue M L B X q i = M.pure q i := by
  have h : ¬∃ g ∈ L, i ∈ B g := by simpa using a
  simp only [glue,h,↓reduceDIte]

theorem beside (u : separated L B) (a : g ∈ L) (b : base M (X g) q (B g))
    (x : i ∈ B g) (h : close i j) : glue M L B X q j = X g j := by
  by_cases t : j ∈ B g
  · exact agree u a t
  have p (k) (e : k ∈ L) (z : j ∈ B k) : False := t ((same u a e x z h).symm ▸ z)
  exact (empty p).trans (b _ t).symm

theorem lawful (u : separated L B)
    (v : ∀ g ∈ L, legal M (X g) ∧ base M (X g) q (B g)) :
    legal M (glue M L B X q) := by
  intro i j h
  by_cases a : ∃ g ∈ L, i ∈ B g
  · obtain ⟨g,e,x⟩ := a
    rw [agree u e x,beside u e (v g e).2 x h]
    exact (v g e).1 _ _ h
  by_cases b : ∃ g ∈ L, j ∈ B g
  · obtain ⟨g,e,x⟩ := b
    rw [agree u e x,beside u e (v g e).2 x (swap h)]
    exact (v g e).1 _ _ h
  simp only [glue,a,b,↓reduceDIte]
  exact M.legal q _ _ h

theorem back (u : separated L B) (a : g ∈ L) (b : base M (X g) q (B g)) :
    crop M (glue M L B X q) q (B g) = X g := by
  ext i
  by_cases k : i ∈ B g
  · exact (on_body _ _ _ k).trans (agree u a k)
  exact (off_body _ _ _ _ _ k).trans (b _ k).symm

theorem defects (u : separated L B)
    (p : ∀ g ∈ L, support M (X g) (D g)) (z : ∀ g ∈ L, D g ⊆ B g) (q : Λ) :
    support M (glue M L B X q) (L.biUnion D) := by
  intro i
  rw [mem_biUnion]
  constructor
  · rintro ⟨g,a,x⟩ ⟨r,y⟩
    rw [agree u a (z g a x)] at y
    exact (p g a i).mp x ⟨r,y⟩
  · intro h
    by_cases a : ∃ g ∈ L, i ∈ B g
    · obtain ⟨g,v,w⟩ := a
      exact ⟨g,v,(p _ v _).mpr (fun e => h (by unfold regular at *; rw [agree u v w]; exact e))⟩
    push Not at a
    exact (h ⟨q,empty a⟩).elim

theorem grows (u : separated L D) (a : g ∈ L) (p : T ∈ parts (D g)) :
    T ∈ parts (L.biUnion D) := by
  obtain ⟨m,c,z,v⟩ := component.mp p
  refine component.mpr ⟨m,c,z.trans (subset_biUnion_of_mem D a),fun i x j y h => ?_⟩
  obtain ⟨k,b,r⟩ := mem_biUnion.mp y
  exact v _ x _ ((same u a b (z x) r h).symm ▸ r) h

theorem origin (u : separated L D) (p : T ∈ parts (L.biUnion D)) :
    ∃ g ∈ L, T ∈ parts (D g) := by
  obtain ⟨a,m⟩ := (component.mp p).1
  obtain ⟨g,x,d⟩ := mem_biUnion.mp ((component.mp p).2.2.1 m)
  obtain ⟨V,b,t⟩ := GridParts.covered d
  have j := GridParts.unique p (grows u x b) m t
  exact ⟨g,x,j.symm ▸ b⟩

theorem smaller (u : separated L B) (z : ∀ g ∈ L, D g ⊆ B g) : separated L D :=
  fun _ a _ b e => ((u _ a _ b e).sub (z _ a)).symm.sub (z _ b) |>.symm

variable (u : separated L (fill ∘ S)) (z : ∀ g ∈ L, D g ⊆ fill (S g))
    (p : ∀ g ∈ L, S g ∈ parts (D g))
include u z p

theorem outer (a : g ∈ L) : S g ∈ tops (L.biUnion D) := by
  have t := smaller u z
  refine top.mpr ⟨grows t a (p g a),fun T m h => ?_⟩
  obtain ⟨k,b,f⟩ := origin t m
  by_cases v : g = k
  · subst k
    exact (top.mp (is_top (p _ a) (z _ a))).2 _ f h
  obtain ⟨i,d⟩ := (component.mp (p g a)).1
  have r := (maximal (p _ b) (z _ b) _ f).1 (h (contains _ d))
  exact (disjoint_left.mp (u g a k b v).disjoint (contains _ d) r).elim

theorem shells : tops (L.biUnion D) = L.image S := by
  ext T
  rw [mem_image]
  constructor
  · intro h
    obtain ⟨k,b,f⟩ := origin (smaller u z) (top.mp h).1
    exact ⟨k,b,(top.mp h).2 _ (grows (smaller u z) b (p k b))
      (maximal (p k b) (z k b) _ f).1⟩
  · rintro ⟨k,b,rfl⟩
    exact outer u z p b

theorem domains {n : ℕ}
    (sizes : ∀ g ∈ L, fill (S g) ⊆ U ∧ (fill (S g)).card ≤ n) :
    fits (L.biUnion D) U n := by
  intro T h
  obtain ⟨k,b,f⟩ := origin (smaller u z) h
  have r := maximal (p k b) (z k b) _ f
  exact ⟨r.1.trans (sizes k b).1,r.2.trans (sizes k b).2⟩

end Dipolar.GridAssembly
