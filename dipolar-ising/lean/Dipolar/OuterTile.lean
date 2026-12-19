module

public import Dipolar.GridAssembly

/-!
# A finite catalogue indexed by the actual cell fillings

The comparison box is only used to bound the catalogue. Every
smaller domain uses precisely the same objects that fit inside it.
The support and the full configuration determine the object uniquely.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.GridPotential Dipolar.GridPath Dipolar.GridOutside
open Dipolar.HullNesting Dipolar.GridParts Dipolar.GridHoles Dipolar.FaceLabel
open Dipolar.CellLabels Dipolar.SingleBody Dipolar.Enclosed
open scoped Classical

namespace Dipolar.OuterTile

variable {A Λ : Type} (M : CellLabels.System A Λ) (q : Λ) (Q : Finset Site) (n : ℕ)

structure Tile where
  S : Finset Site
  x : Site → A
  valid : body M x q S
  domain : fill S ⊆ Q
  area : (fill S).card ≤ n

variable {M q Q n}
variable (g : Tile M q Q n)

def box := fill g.S
def bad := (box g).filter fun i => ¬regular M g.x i

theorem mark : support M g.x (bad g) := full g.valid.2.1

theorem shell : g.S ∈ parts (bad g) := by
  obtain ⟨D,p,k⟩ := g.valid.2.2
  exact exact_support p (mark g) ▸ k

theorem live : g.S.Nonempty := (component.mp (shell g)).1
theorem joins : connected g.S := (component.mp (shell g)).2.1

theorem inside : bad g ⊆ box g := contained (mark g) g.valid.2.1

theorem active : (box g).Nonempty := (live g).mono (contains _)

theorem top : g.S ∈ tops (bad g) := is_top (shell g) (inside g)

theorem location : g.S ⊆ Q := (contains _).trans g.domain

theorem status (h : Tile M q Q n) (a : g.S = h.S) (b : g.x = h.x) : g = h := by
  cases g; cases h
  simp only at a b
  subst_vars
  rfl

theorem identify (h : Tile M q Q n) (p : g.x = h.x) : g = h := by
  have k := mark g
  rw [p] at k
  have z := exact_support k (mark h)
  exact status g h (only (shell h) (inside h) (z ▸ top g)) p

theorem restricted (h : Tile M q Q n)
    (p : ∀ i ∈ Q, g.x i = h.x i) : g = h := by
  apply identify g h
  ext i
  by_cases c : i ∈ Q
  · exact p _ c
  exact (g.valid.2.1 _ (fun t => c (g.domain t))).trans
    (h.valid.2.1 _ (fun t => c (h.domain t))).symm

instance [Finite A] : Finite (Tile M q Q n) :=
  Finite.of_injective (fun h : Tile M q Q n => fun i : Q => h.x i)
    (fun _ _ p => restricted _ _ (fun i v => congrFun p ⟨i,v⟩))

instance [Fintype A] : Fintype (Tile M q Q n) := Fintype.ofFinite _

theorem gaps {S T : Finset Site} : Disjoint T (fence S) ↔ apart S T := by
  rw [disjoint_left]
  exact ⟨fun e i x j y k => e y (near.mpr ⟨i,x,k⟩),fun e j y k => by
    obtain ⟨i,x,v⟩ := near.mp k
    exact e _ x _ y v⟩

variable (M q Q n)
variable (cost : Tile M q Q n → ℝ) (J : Tile M q Q n → Tile M q Q n → ℝ)
variable (sym : ∀ g h, J g h = J h g) (diag : ∀ g, J g g = 0)

def gas (sym : ∀ g h, J g h = J h g) (diag : ∀ g, J g g = 0) : Thermal.Hulls.Model Site (Tile M q Q n) where
  body := box
  fence g := fence (box g)
  live := active
  inside _ := GridHoles.covered _
  symm _ _ := by rw [gaps,gaps]; exact ⟨apart.symm,apart.symm⟩
  cost := cost
  link := J
  symmetric := sym
  diagonal := diag

theorem local_gas : CutSites.Local (gas M q Q n cost J sym diag) := by
  constructor
  · exact fun h => connected_iff.mp (joined (live h) (joins h))
  · intro h i b
    obtain ⟨a,x,y⟩ := near.mp b
    exact ⟨a,x,swap y⟩

end Dipolar.OuterTile
