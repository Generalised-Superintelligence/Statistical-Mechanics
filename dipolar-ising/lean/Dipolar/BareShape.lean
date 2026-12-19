module

public import Dipolar.HoleCut

/-!
# The last tile after emptying the holes

At fixed record there is just one tile with no further defects.
It is the output of any order of erasure. A single erasure is
injective once the filling of the removed hole is kept.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.GridPotential Dipolar.GridPath Dipolar.GridOutside
open Dipolar.HullNesting Dipolar.GridParts Dipolar.GridHoles Dipolar.FaceLabel
open Dipolar.CellLabels Dipolar.SingleBody Dipolar.Enclosed Dipolar.OuterTile
open Dipolar.ShapeRecord Dipolar.HoleCut
open scoped Classical

namespace Dipolar.BareShape

variable {A Λ : Type} {M : CellLabels.System A Λ} {q r : Λ} {Q H S : Finset Site} {n : ℕ}
variable {g k : Tile M q Q n} {i : Site}

def bare (g : Tile M q Q n) := bad g = g.S

theorem split (p : Piece g H r) (v : Piece k H r) (e : record g = record k)
    (a : cut p = cut v) (b : crop M g.x r (room g.S H) = crop M k.x r (room g.S H)) :
    g = k := by
  apply OuterTile.identify
  funext i
  by_cases h : i ∈ room g.S H
  · have j := congrFun b i
    rw [on_body _ _ _ h,on_body _ _ _ h] at j
    exact j
  have j := congrFun (congrArg Tile.x a) i
  simpa only [cut,← same e,clear,h,↓reduceIte] using j

theorem exists_tile (g : Tile M q Q n) :
    ∃ k : Tile M q Q n, record k = record g ∧ bare k := by
  obtain ⟨t,y⟩ := extend (live g) (joins g) (direction g.valid.1 (mark g) (shell g) q)
  let k : Tile M q Q n := ⟨g.S,isolate M g.x g.S t,
    ⟨isolate_legal g.valid.1 (mark g) (shell g) y,
      alone g.valid.1 (mark g) g.valid.2.1 (OuterTile.top g) y,
      g.S,isolate_support (mark g) (shell g) t,
      component.mpr ⟨live g,joins g,Subset.refl _,fun _ _ _ v _ => v⟩⟩,g.domain,g.area⟩
  refine ⟨k,Prod.ext rfl ?_,exact_support (mark k) (isolate_support (mark g) (shell g) t)⟩
  funext i
  change crop M (isolate M g.x g.S t) q (fence g.S) i = crop M g.x q (fence g.S) i
  by_cases z : i ∈ fence g.S
  · obtain ⟨j,u,v⟩ := near.mp z
    rw [on_body _ _ _ z,on_body _ _ _ z,fixed (mark g) (shell g) y u v]
  simp [crop,z]

theorem unique (e : record g = record k) (a : bare g) (b : bare k) : g = k := by
  have u := mark g
  have v := mark k
  rw [show bad g = g.S from a] at u
  rw [show bad k = k.S from b,← same e] at v
  apply OuterTile.identify
  funext i
  by_cases z : i ∈ g.S
  · exact same_on e i (GridHoles.covered g.S z)
  obtain ⟨j,l,w,t,y,d⟩ := entrance (live g) z
  have h := same_on e j (near.mpr ⟨t,y,d⟩)
  have f := Link.const l (f := label M g.x q) (fun _ _ => align g.valid.1 u q)
  have c := Link.const l (f := label M k.x q) (fun _ _ => align k.valid.1 v q)
  have r := (realize (q := q) u w).symm.trans (h.trans (realize (q := q) v w))
  rw [realize (q := q) u z,realize (q := q) v z,f,c,M.inj j r]

theorem account (g : Tile M q Q n) (x : i ∈ bad g) (v : i ∉ g.S) :
    ∃ H ∈ holes g.S, i ∈ room g.S H := by
  obtain ⟨J,b,k⟩ := GridParts.covered x
  obtain ⟨H,h,t⟩ := under (shell g) (inside g) b (show J ≠ g.S by rintro rfl; contradiction)
  exact ⟨H,h,t (contains J k)⟩

end Dipolar.BareShape
