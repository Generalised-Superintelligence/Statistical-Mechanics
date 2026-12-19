module

public import Dipolar.OrbitExpansion

/-!
# An extensive bound for a compatible family of decorated outer contours
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.EdgeBoundary Dipolar.Stationary
open Dipolar.GibbsStability Dipolar.LabelSlope Dipolar.SpinWindow
open Dipolar.CellInsertion Dipolar.OuterTile Dipolar.CellLabels Dipolar.ThermalInput
open Dipolar.ThermalDisplacement Dipolar.FiniteChange
open Dipolar.BoundaryBudget (mass)
open Thermal Thermal.HullGas
open scoped Classical
namespace Dipolar.CargoBound

variable {A Λ W Ω : Type} [Zero W] {M : CellLabels.System A Λ}
variable {E : CellTest.Input M W Ω} {q : Λ} {x : ℝ} {D U : Finset Site}

abbrev gas (E : CellTest.Input M W Ω) (q : Λ) (D : Finset Site) :=
  CellGas.model (E.P 0) q D (D.card+1)

theorem family (j : FieldCharge.bound E q x)
    {L : Finset (Cargo M q D)} {src : Cargo M q D → ℝ}
    (r : StaticField.valid E.m E.v E.r (gas E q D) (CellGas.mark (E.P 0)) U src)
    (v : (gas E q D).legal U L) :
    HullGas.score (gas E q D) src L ≤ L.card*x := by
  induction L using Finset.induction_on generalizing src U with
  | empty => simp [HullGas.score]
  | @insert g L a ih =>
    let G := gas E q D
    have h := CellGas.system q D (D.card+1) (E.fields 0)
    have b := mem_insert_self g L
    have e := v.1 g b
    have t : G.cost g + src g ≤ x := by
      obtain ⟨f,z,k⟩ := r
      rw [k _ e,CellGas.shell]
      exact j D g f (StaticField.shrink h.main (MarkInteraction.shorter h) z e)
    have p : G.body g ⊆ U \ (U \ G.fence g) :=
      fun i u => mem_sdiff.mpr ⟨e u,fun s => (mem_sdiff.mp s).2 (G.inside g u)⟩
    have i := MarkInteraction.append h r sdiff_subset p (show |(1:ℝ)| ≤ 1 by norm_num)
    have y : G.legal (U \ G.fence g) L := by
      simpa only [erase_insert a] using Hulls.Model.remove v b
    have z : HullGas.shift src (G.link g) 1 = frozen G src g := by
      funext t
      simp [HullGas.shift,frozen]
    rw [z] at i
    rw [addition _ _ a,card_insert_of_notMem a,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ x]
    exact add_le_add t (ih i y)

theorem total (j : FieldCharge.bound E q x) {L : Finset (Cargo M q D)}
    (u : TileMap.fits L U) : CellScore.score (E.P 0) q (TileMap.join L) U 0 ≤ L.card*x := by
  have h := CellGas.system q D (D.card+1) (E.fields 0)
  rw [CellPartition.energy (E.P 0) u (fun _ _ => rfl)]
  exact family j ⟨0,StaticField.zero h.main (MarkInteraction.shorter h) E.m U,fun _ _ => rfl⟩
    ((CellGas.legal (E.P 0) _).mpr u)

end Dipolar.CargoBound
