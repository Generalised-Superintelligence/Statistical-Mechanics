module

public import Thermal.SourceTilt
public import Mathlib.Data.Finset.Powerset

/-!
# A finite gas of decorated hulls

Each object occupies a nonempty set of sites. Its fence contains
those sites and the extra sites excluded by the separation rule.
The decoration can include an arbitrary legal filling of the hull.
Removing a specified occupied hull leaves exactly the same gas on
the domain with its fence removed.
-/

@[expose] public section
noncomputable section
open Finset

namespace Thermal.Hulls

structure Model (I Γ : Type*) where
  body : Γ → Finset I
  fence : Γ → Finset I
  live : ∀ g, (body g).Nonempty
  inside : ∀ g, body g ⊆ fence g
  symm : ∀ g k, Disjoint (body k) (fence g) ↔ Disjoint (body g) (fence k)
  cost : Γ → ℝ
  link : Γ → Γ → ℝ
  symmetric : ∀ g k, link g k = link k g
  diagonal : ∀ g, link g g = 0

namespace Model

variable {I Γ : Type*}
variable (G : Model I Γ)

def legal (D : Finset I) (A : Finset Γ) :=
  (∀ g ∈ A, G.body g ⊆ D) ∧
    ∀ g ∈ A, ∀ k ∈ A, g ≠ k → Disjoint (G.body k) (G.fence g)

variable {G} {A B : Finset Γ} {D T : Finset I} {g k : Γ} {i : I}

theorem reduce (h : G.legal D A) (u : B ⊆ A) : G.legal D B :=
  ⟨fun _ b => h.1 _ (u b),fun _ b _ c => h.2 _ (u b) _ (u c)⟩

theorem grow (h : G.legal D A) (u : D ⊆ T) : G.legal T A :=
  ⟨fun _ b => (h.1 _ b).trans u,h.2⟩

theorem separate (h : G.legal D A) (b : g ∈ A) (c : k ∈ A) (d : g ≠ k) :
    Disjoint (G.body g) (G.body k) :=
  (h.2 k c g b d.symm).mono_right (G.inside k)

theorem unique (h : G.legal D A) (b : g ∈ A) (c : k ∈ A)
    (x : i ∈ G.body g) (y : i ∈ G.body k) : g = k := by
  by_contra n
  exact disjoint_left.mp (separate h b c n) x y

variable [DecidableEq I] [DecidableEq Γ]

theorem remove (h : G.legal D A) (z : g ∈ A) :
    G.legal (D \ G.fence g) (A.erase g) := by
  refine ⟨?_,(reduce h (erase_subset ..)).2⟩
  intro k b i m
  obtain ⟨d,c⟩ := mem_erase.mp b
  exact mem_sdiff.mpr ⟨h.1 k c m,disjoint_left.mp (h.2 g z k c d.symm) m⟩

omit [DecidableEq Γ] in
theorem missing (h : G.legal (D \ G.fence g) A) : g ∉ A := by
  intro b
  obtain ⟨i,e⟩ := G.live g
  exact (mem_sdiff.mp (h.1 g b e)).2 (G.inside g e)

theorem put (w : G.body g ⊆ D) (h : G.legal (D \ G.fence g) A) :
    G.legal D (insert g A) := by
  have d (k) (c : k ∈ A) : Disjoint (G.body k) (G.fence g) :=
    disjoint_left.mpr fun _ m => (mem_sdiff.mp (h.1 k c m)).2
  constructor
  · intro k b
    rcases mem_insert.mp b with rfl|c
    · exact w
    · exact (h.1 k c).trans sdiff_subset
  · intro j b k c n
    rcases mem_insert.mp b with rfl|u
    · exact d k ((mem_insert.mp c).resolve_left n.symm)
    rcases mem_insert.mp c with rfl|v
    · exact (G.symm _ _).mp (d _ u)
    · exact h.2 j u k v n

omit [DecidableEq Γ] in
theorem vacant (h : G.legal D A) :
    G.legal (D.erase i) A ↔ ∀ g ∈ A, i ∉ G.body g := by
  constructor
  · exact fun v g u e => (mem_erase.mp (v.1 g u e)).1 rfl
  · intro v
    exact ⟨fun g b j e => mem_erase.mpr ⟨by rintro rfl; exact v g b e,h.1 g b e⟩,h.2⟩

variable (G)

def covering (A : Finset Γ) (i : I) := A.filter fun g => i ∈ G.body g

omit [DecidableEq Γ] in
theorem none {G : Model I Γ} (h : G.legal D A) :
    G.covering A i = ∅ ↔ G.legal (D.erase i) A := by
  rw [vacant h]
  simp [covering,filter_eq_empty_iff]

omit [DecidableEq Γ] in
theorem occupied {G : Model I Γ} (h : G.legal D A) (b : g ∈ A) (m : i ∈ G.body g) :
    G.covering A i = {g} := by
  ext k
  exact ⟨fun w => mem_singleton.mpr (unique h (mem_filter.mp w).1 b (mem_filter.mp w).2 m),
    fun w => by rw [mem_singleton.mp w]; exact mem_filter.mpr ⟨b,m⟩⟩

end Model
end Thermal.Hulls
