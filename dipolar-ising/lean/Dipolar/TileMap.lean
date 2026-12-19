module

public import Dipolar.OuterTile

/-!
# Recovering the occupied tiles

Restriction of the glued configuration to the body of an occupied
tile recovers the tile. The map is injective even if one allows
all finite packings in the comparison catalogue.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.GridPotential Dipolar.GridPath Dipolar.GridOutside
open Dipolar.HullNesting Dipolar.CellLabels Dipolar.SingleBody Dipolar.Enclosed
open Dipolar.OuterTile
open scoped Classical

namespace Dipolar.TileMap

variable {A Λ : Type} {M : CellLabels.System A Λ} {q : Λ} {Q U : Finset Site} {n : ℕ}
variable {L V : Finset (Tile M q Q n)}

def join (L : Finset (Tile M q Q n)) := GridAssembly.glue M L box Tile.x q
def free (L : Finset (Tile M q Q n)) := GridAssembly.separated L box
def fits (L : Finset (Tile M q Q n)) (U : Finset Site) := (∀ g ∈ L, box g ⊆ U) ∧ free L

theorem model (cost : Tile M q Q n → ℝ) (J : Tile M q Q n → Tile M q Q n → ℝ)
    (sym : ∀ g h, J g h = J h g) (diag : ∀ g, J g g = 0) :
    (gas M q Q n cost J sym diag).legal U L ↔ fits L U := by
  exact and_congr_right fun _ =>
    ⟨fun d _ a _ b e => gaps.mp (d _ a _ b e),fun d _ a _ b e => gaps.mpr (d _ a _ b e)⟩

variable (u : free L)
include u

theorem law : legal M (join L) :=
  GridAssembly.lawful u (fun g _ => ⟨g.valid.1,g.valid.2.1⟩)

theorem bad_set : support M (join L) (L.biUnion bad) :=
  GridAssembly.defects u (fun g _ => mark g) (fun g _ => inside g) _

theorem shells : GridParts.tops (L.biUnion bad) = L.image Tile.S :=
  GridAssembly.shells (S := Tile.S) u (fun g _ => inside g) (fun g _ => shell g)

theorem bounds (p : ∀ g ∈ L, box g ⊆ U) :
    Enclosed.fits (L.biUnion bad) U n :=
  GridAssembly.domains (S := Tile.S) u (fun g _ => inside g) (fun g _ => shell g)
    (fun g e => ⟨p _ e,g.area⟩)

theorem recovers {g : Tile M q Q n} (v : g ∈ L) :
    crop M (join L) q (box g) = g.x :=
  GridAssembly.back u v g.valid.2.1

theorem determines (v : free V) (h : join L = join V) : L ⊆ V := by
  have p := bad_set u
  rw [h] at p
  have y : L.image Tile.S = V.image Tile.S := by
    rw [← shells u,← shells v,exact_support p (bad_set v)]
  intro g k
  obtain ⟨f,d,j⟩ := mem_image.mp (show g.S ∈ V.image Tile.S from y ▸ mem_image_of_mem Tile.S k)
  have a := recovers v d
  change crop M (join V) q (fill f.S) = f.x at a
  rw [← h,j] at a
  exact status f g j (a.symm.trans (recovers u k)) ▸ d

theorem injection (v : free V) (h : join L = join V) : L = V :=
  Subset.antisymm (determines u v h) (determines v u h.symm)

omit u in
theorem output (t : fits L U) : allowed M q U n (join L) := by
  refine ⟨law t.2,fun i e => GridAssembly.empty (fun g a r => e (t.1 g a r)),_,
    bad_set t.2,bounds t.2 t.1⟩

omit u in
theorem onto (p : U ⊆ Q) {x : Site → A} (a : allowed M q U n x) :
    ∃ L : Finset (Tile M q Q n), fits L U ∧ join L = x := by
  obtain ⟨h,b,D,t,d⟩ := a
  let y (s : ↥(GridParts.tops D)) : Tile M q Q n :=
    ⟨s.1,crop M x q (fill s.1),SingleBody.take h t b s.2,
      (d _ (GridParts.top.mp s.2).1).1.trans p,(d _ (GridParts.top.mp s.2).1).2⟩
  let L := univ.image y
  have member (s : ↥(GridParts.tops D)) : y s ∈ L := mem_image_of_mem y (mem_univ _)
  have u : free L := by
    intro g e k v j
    obtain ⟨s,_,rfl⟩ := mem_image.mp e
    obtain ⟨r,_,rfl⟩ := mem_image.mp v
    exact GridParts.isolated s.2 r.2 (fun w => j (congrArg y (Subtype.ext w)))
  refine ⟨L,⟨?_,u⟩,?_⟩
  · intro g e
    obtain ⟨s,_,rfl⟩ := mem_image.mp e
    exact (d _ (GridParts.top.mp s.2).1).1
  ext i
  by_cases c : GridExterior.clearOf (GridParts.tops D) i
  · have v : ∀ g ∈ L, i ∉ box g := by
      intro g e
      obtain ⟨s,_,rfl⟩ := mem_image.mp e
      exact c _ s.2
    exact (GridAssembly.empty v).trans (exterior h t b c).symm
  unfold GridExterior.clearOf at c
  push Not at c
  obtain ⟨S,s,e⟩ := c
  exact (GridAssembly.agree (M := M) (q := q) (X := Tile.x)
    u (member ⟨S,s⟩) e).trans (on_body M x q e)

end Dipolar.TileMap
