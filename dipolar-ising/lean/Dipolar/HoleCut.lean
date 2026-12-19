module

public import Dipolar.ShapeRecord

/-!
# Cutting out a hole without disturbing its parent

Replace its reduced domain by the pure filling appropriate to
the hole. The collar stays in place. The operation preserves the
record and leaves an occupied tile in the same catalogue.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.GridPotential Dipolar.GridPath Dipolar.GridOutside
open Dipolar.HullNesting Dipolar.GridParts Dipolar.GridHoles Dipolar.FaceLabel
open Dipolar.CellLabels Dipolar.SingleBody Dipolar.Enclosed Dipolar.OuterTile
open Dipolar.ShapeRecord
open scoped Classical

namespace Dipolar.HoleCut

variable {A Λ : Type} {M : CellLabels.System A Λ} {q r : Λ} {Q H S : Finset Site} {n : ℕ}
variable {x : Site → A} {i : Site}

def clear (M : CellLabels.System A Λ) (x : Site → A) (r : Λ) (S : Finset Site) (i : Site) :=
  if i ∈ S then M.pure r i else x i

theorem erase (h : legal M x) (e : outsideLabel M x r S) : legal M (clear M x r S) := by
  intro i j v
  by_cases a : i ∈ S <;> by_cases b : j ∈ S <;> simp only [clear,a,b,↓reduceIte]
  · exact M.legal r _ _ v
  · rw [e j ⟨b,i,a,v⟩]
    exact M.legal r _ _ v
  · rw [e i ⟨a,j,b,swap v⟩]
    exact M.legal r _ _ v
  · exact h _ _ v

theorem remain {D : Finset Site} (h : support M x D) (S : Finset Site) (r : Λ) :
    support M (clear M x r S) (D \ S) := by
  intro i
  by_cases a : i ∈ S
  · have g : regular M (clear M x r S) i := ⟨r,by simp [clear,a]⟩
    simp [a,g]
  · rw [mem_sdiff,h i]; simp [regular,clear,a]

variable (g : Tile M q Q n)

structure Piece (g : Tile M q Q n) (H : Finset Site) (r : Λ) : Prop where
  member : H ∈ holes g.S
  label : consistent (M := M) g.S g.x r H

theorem piece (h : H ∈ holes g.S) : ∃ r, Piece g H r := by
  obtain ⟨r,z⟩ := assignment g.valid.1 (mark g) (shell g) q h
  exact ⟨r,h,z⟩

variable {g} {k : Tile M q Q n} (p : Piece g H r)
include p

theorem transfer (e : record g = record k) : Piece k H r := by
  constructor
  · rw [← same e]
    exact p.member
  · rw [← same e]
    exact frozen e p.label

theorem unchanged : outsideLabel M g.x r (room g.S H) :=
  fun i v => p.label i (bank_room p.member v).1 (bank_room p.member v).2

theorem earlier {m : ℕ} (u : n ≤ m+1) :
    allowed M r (room g.S H) m (crop M g.x r (room g.S H)) :=
  hole g.valid.1 (mark g) (shell g) (inside g) p.member (g.area.trans u) p.label

theorem stays : body M (clear M g.x r (room g.S H)) q g.S := by
  refine ⟨erase g.valid.1 (unchanged p),fun i x => ?_,_,remain (mark g) _ _,?_⟩
  · have v : i ∉ room g.S H := fun a => x (inner p.member (mem_sdiff.mp a).1).1
    simpa only [clear,v,↓reduceIte] using g.valid.2.1 i x
  · obtain ⟨w,y,c,b⟩ := component.mp (shell g)
    exact component.mpr ⟨w,y,fun i z => mem_sdiff.mpr ⟨c z,fun a =>
      (mem_sdiff.mp a).2 (GridHoles.covered _ z)⟩,fun i j k t => b i j k (mem_sdiff.mp t).1⟩

def cut (v : Piece g H r) : Tile M q Q n :=
  ⟨g.S,clear M g.x r (room g.S H),stays v,g.domain,g.area⟩

theorem shape : record (cut p) = record g := by
  refine Prod.ext rfl ?_
  funext i
  change crop M (clear M g.x r (room g.S H)) q (fence g.S) i =
    crop M g.x q (fence g.S) i
  by_cases h : i ∈ fence g.S
  · have k : i ∉ room g.S H := fun e => (mem_sdiff.mp e).2 h
    simp [crop,h,clear,k]
  · simp [crop,h]

theorem lost : bad (cut p) = bad g \ room g.S H :=
  exact_support (mark _) (remain (mark g) _ _)

end Dipolar.HoleCut
