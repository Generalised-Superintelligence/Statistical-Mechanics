module

public import Dipolar.CellPartition
public import Dipolar.AreaCosts

/-!
# Cutoff comparisons in one common catalogue

A configuration of the previous cutoff fits the new domain.
Conversely removing the new layer from the larger catalogue
recovers exactly the previous table. This proves the equality
of partition sums even in an arbitrary admissible source.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.CellLabels Dipolar.SingleBody
open Dipolar.Enclosed Dipolar.OuterTile Dipolar.CellScore Dipolar.CellGas
open Dipolar.CellTable
open Thermal Thermal.Cavity
open scoped Classical
namespace Dipolar.TileComparison

variable {A Λ W Ω : Type} [Zero W] {M : CellLabels.System A Λ}
variable {q : Λ} {Q U : Finset Site} {n k : ℕ} {f : CellScore.Field W}
variable (P : Weights M W) (d : Code M Ω)

theorem bigger {x : Site → A} (v : allowed M q U n x) (h : n ≤ k) : allowed M q U k x := by
  obtain ⟨a,b,D,e,u⟩ := v
  exact ⟨a,b,D,e,fun S t => ⟨(u S t).1,(u S t).2.trans h⟩⟩

variable [Fintype A]

theorem same {L : Finset (Tile M q Q n)}
    (p : L ∈ HullGas.plans (model P q Q n) U) (t : ∀ i ∈ U, f i 0 = 0) :
    (family d P k q U f).score (state d L) =
      (EraseContour.outer (model P q Q n) (CellGas.mark P) U f).score L := by
  have b := (CellGas.legal P L).mp ((HullGas.mem _).mp p)
  change score P q (d.write (d.read (TileMap.join L))) U f = _
  rw [d.recover _ (TileMap.law b.2)]
  exact CellPartition.energy P b t

theorem previous (h : k ≤ n) (v : U ⊆ Q) (t : ∀ i ∈ U, f i 0 = 0) :
    embeds (family d P k q U f).states (family d P k q U f).score
      (EraseContour.outer (model P q Q n) (CellGas.mark P) U f) 0 := by
  have pre (x) (e : x ∈ (family d P k q U f).states) :
      ∃ L ∈ HullGas.plans (model P q Q n) U, state d L = x := by
    rw [← mem_image,CellTable.onto d P v f,entry]
    obtain ⟨y,u,a⟩ := (entry d P x _).mp e
    exact ⟨y,bigger u h,a⟩
  choose! r a b using pre
  refine ⟨r,fun x i y j e => (b x i).symm.trans ((congrArg (state d) e).trans (b y j)),a,?_⟩
  intro x e
  rw [zero_add,← same P d (k := k) (a x e) t,b x e]

def filtered (q : Λ) (Q U : Finset Site) (n k : ℕ) :=
  (HullGas.plans (model P q Q n) U).filter
    fun L => ∀ g ∈ L, (box g).card ≤ k

theorem image (h : k ≤ n) (v : U ⊆ Q) (q : Λ) (f : CellScore.Field W) :
    (filtered P q Q U n k).image (state d) = (family d P k q U f).states := by
  ext x
  rw [mem_image,entry]
  constructor
  · rintro ⟨L,e,rfl⟩
    obtain ⟨a,b⟩ := mem_filter.mp e
    have u := (CellGas.legal P _).mp ((HullGas.mem _).mp a)
    have t := GridAssembly.domains (D := bad) (S := Tile.S) u.2
      (fun g _ => inside g) (fun g _ => shell g) (fun g c => ⟨u.1 g c,b g c⟩)
    exact ⟨TileMap.join L,⟨TileMap.law u.2,(TileMap.output u).2.1,_,TileMap.bad_set u.2,t⟩,rfl⟩
  · rintro ⟨y,p,rfl⟩
    obtain ⟨L,t,e⟩ := TileMap.onto v (bigger p h)
    refine ⟨L,mem_filter.mpr ⟨(HullGas.mem _).mpr ((CellGas.legal P _).mpr t),?_⟩,
      congrArg d.read e⟩
    obtain ⟨D,a,b⟩ := p.2.2
    have z := TileMap.bad_set t.2
    rw [e] at z
    rw [← exact_support z a] at b
    intro g c
    have m : g.S ∈ GridParts.tops (L.biUnion bad) := by
      rw [TileMap.shells t.2]
      exact mem_image_of_mem _ c
    exact (b _ (GridParts.top.mp m).1).2

theorem trim (n : ℕ) (v : U ⊆ Q) (q : Λ) :
    Real.log (LayerCost.shorter (model P q Q (n+1)) U 0 (n+1)) =
      logSum (family d P n q U 0) := by
  have c : Set.InjOn (state (q := q) (Q := Q) (n := n+1) d) ↑(filtered P q Q U (n+1) n) :=
    (one d P).mono (Finset.coe_subset.mpr (filter_subset ..))
  rw [logSum,mass,← image P d (Nat.le_succ n) v q 0,sum_image c]
  unfold LayerCost.shorter filtered
  congr 1
  have u (L : Finset (Tile M q Q (n+1))) :
      (∀ g ∈ L, ((model P q Q (n+1)).body g).card < n+1) ↔
      (∀ g ∈ L, (box g).card ≤ n) := by
    simp only [Nat.lt_succ_iff]; rfl
  rw [filter_congr (fun L _ => u L)]
  refine sum_congr rfl fun L t => ?_
  rw [same P d (mem_filter.mp t).1 (by simp)]
  simp [EraseContour.outer,show StaticField.score (model P q Q (n+1)) (CellGas.mark P) 0 = 0 by
    ext; simp [StaticField.score]]

end Dipolar.TileComparison
