module

public import Dipolar.CellTable

/-!
# Exact partition function of the contour gas

Group the local terms by body and the interaction by ordered pairs
of bodies. Interactions inside one body are already in its cost.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.CellLabels Dipolar.SingleBody
open Dipolar.OuterTile Dipolar.CellScore Dipolar.CellGas
open Thermal Thermal.Cavity
open scoped Classical
namespace Dipolar.CellPartition

variable {A Λ W Ω : Type} [Zero W] {M : CellLabels.System A Λ}
variable {q : Λ} {Q U : Finset Site} {n : ℕ} {L : Finset (Tile M q Q n)}
variable (P : Weights M W) (d : CellTable.Code M Ω) (h : TileMap.fits L U)

include h

theorem collapse (f : Site → A → ℝ) (a : ∀ i ∈ U, f i (M.pure q i) = 0) :
    ∑ i ∈ U, f i (TileMap.join L i) =
      ∑ g ∈ L, ∑ i ∈ box g, f i (g.x i) := by
  have l : L.biUnion box ⊆ U := biUnion_subset.mpr h.1
  rw [← sum_subset l, sum_biUnion]
  · exact sum_congr rfl fun g v => sum_congr rfl fun i t =>
      congrArg (f i) (GridAssembly.agree h.2 v t)
  · exact fun _ b _ c e => (h.2 _ b _ c e).disjoint
  · intro i k r
    have p (g) (e : g ∈ L) : i ∉ box g := fun v => r (mem_biUnion.mpr ⟨g,e,v⟩)
    exact (congrArg (f i) (GridAssembly.empty p)).trans (a i k)

theorem pairs : between P (TileMap.join L) U (TileMap.join L) U =
    ∑ g ∈ L, ∑ k ∈ L, between P g.x (box g) k.x (box k) := by
  unfold between
  rw [collapse h (fun i x => CellScore.row P (TileMap.join L) U i (P.mark i x))
    (fun i _ => by simp [P.clean,CellScore.row,P.vanish])]
  refine sum_congr rfl (fun g _ => ?_)
  rw [sum_comm (s := L)]
  refine sum_congr rfl (fun i _ => ?_)
  exact collapse h (fun j x => P.pair i j (P.mark i (g.x i)) (P.mark j x))
    (fun j _ => by rw [P.clean,CellScore.right])

theorem diagonal (g : Tile M q Q n) (e : g ∈ L) :
    ∑ k ∈ L, between P g.x (box g) k.x (box k) =
      between P g.x (box g) g.x (box g) + HullGas.total (link P g) L := by
  unfold HullGas.total
  rw [← add_sum_erase _ _ e,← add_sum_erase L (link P g) e,CellGas.diagonal,zero_add]
  exact congrArg (_ + ·) (sum_congr rfl fun k y =>
    (pair P (h.2 g e k (mem_erase.mp y).2 (mem_erase.mp y).1.symm).disjoint).symm)

theorem energy {f : CellScore.Field W} (t : ∀ i ∈ U, f i 0 = 0) :
    score P q (TileMap.join L) U f =
      HullGas.score (model P q Q n) (StaticField.score (model P q Q n) (CellGas.mark P) f) L := by
  rw [score,pairs P h]
  have c := collapse h (fun i a => P.localTerm i a - P.pure q + f i (P.mark i a))
    (fun i x => by rw [P.label,P.clean,t i x]; ring)
  unfold single
  rw [c,sum_div,← sum_add_distrib]
  refine sum_congr rfl fun g e => ?_
  rw [diagonal P h g e,CellGas.shell]
  change _ = score P q g.x (box g) f + HullGas.total (link P g) L / 2
  unfold score single
  ring

omit h in
theorem exact [Fintype A] (c : U ⊆ Q) {f : CellScore.Field W} (t : ∀ i ∈ U, f i 0 = 0)
    (q : Λ) (n : ℕ) :
    logSum (CellTable.family d P n q U f) =
    Real.log (HullGas.Z (model P q Q n) U (StaticField.score (model P q Q n) (CellGas.mark P) f)) := by
  rw [logSum,mass,← CellTable.onto d P c f,sum_image (CellTable.one d P)]
  congr 1
  refine sum_congr rfl fun L x => ?_
  have b := (CellGas.legal P L).mp ((HullGas.mem _).mp x)
  change Real.exp (score P q (d.write (d.read (TileMap.join L))) U f) = _
  rw [d.recover _ (TileMap.law b.2),energy P b t]

end Dipolar.CellPartition
