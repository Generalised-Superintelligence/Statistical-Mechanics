module

public import Dipolar.SpinReading
public import Dipolar.LabelPressure

/-!
# Cancellation of the scalar channel

The translated domain can leave the original comparison catalogue.
Pad it by all the finitely many motions of a period cell before
forming the objects. Only zero-source averages are compared.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.GibbsEnergy
open Dipolar.SpinCutoff Dipolar.LabelSlope Dipolar.SquareMotion Dipolar.LabelMotion
open Dipolar.SpinMotion Dipolar.CellHamiltonian Dipolar.SpinReading
open Dipolar.ThermalInput Dipolar.RegionShift Dipolar.CollarMean
open Thermal.SquareSignal Thermal.HullGas
open scoped Classical
namespace Dipolar.ThermalSymmetry

variable {A : OrbitPair} {β : ℝ} {q : A.Label} {d : Site}

theorem reverse (e : act (slide d true) q.val = q.val) (i : Site) (x : State) :
    test q (i+d) (move (slide d true) x) = -test q i x := by
  have u (y : Config) : spin (i+d) (act (slide d true) y) = -spin i y :=
    SquareMotion.sign (slide d true) y i
  have k := u q.val
  rw [e] at k
  rw [test,move,SpinTable.unpack,SpinReading.difference,u,k,test,SpinReading.difference]
  ring

variable (c : A.Setup) (b : 0 < β) (z : ℝ) (n : ℕ)
include b in
theorem flip (e : act (slide d true) q.val = q.val) (D : Finset Site) (x : Site) :
    CellExpectation.average (table (weights c β z) n q (translate D d)) (test q (x+d)) =
      -CellExpectation.average (table (weights c β z) n q D) (test q x) := by
  have s := c.data.symmetric
  have f := BinaryEnergy.physical_energy c b z
  rw [← LabelMotion.carry D d true,CellExpectation.average,CellExpectation.average,
    SpinMotion.partition s f (q := q) (a := q) e,
    SpinMotion.integral s f (q := q) (a := q) e]
  simp only [reverse e,mul_neg,sum_neg_distrib,neg_div]

def pad (k : ℕ) (Q : Finset Site) (a : Site) :=
  Q ∪ (SpectralLaw.box k).biUnion fun i => translate Q (motion k a i)

theorem covers {k : ℕ} {U Q : Finset Site} {a i : Site} (s : U ⊆ Q)
    (l : i ∈ SpectralLaw.box k) : translate U (motion k a i) ⊆ pad k Q a :=
  fun _ e => mem_union_right _ (mem_biUnion.mpr
    ⟨i,l,image_mono (fun y => y + motion k a i) s e⟩)

theorem neutral (q : A.Label) (Q : Finset Site) :
    CellTest.neutral (tables c b.le) z n q Q := by
  obtain ⟨a,w⟩ := opposite_move c q
  let R := pad c.n Q a
  have k : Q ⊆ R := subset_union_left
  have p := fields c b.le z
  let G := CellGas.model (weights c β z) q R n
  refine ⟨R,k,reading,(CellGas.system q R n p).unit,local_test β z,
    fun D _ i _ => SpinReading.average c β z q R D n i,?_⟩
  intro U v
  refine ⟨a,fun i l => ⟨StaticField.absent p.main (CellChannels.short p) _ _ _ _,?_⟩⟩
  intro x
  change avg G (translate U (motion c.n a i)) 0 (reading (x+partner c.n a i)) =
    -avg G U 0 (reading (x+i))
  have j : translate U (motion c.n a i) ⊆ R := covers v l
  unfold G
  rw [SpinReading.mean c β z j,SpinReading.mean c β z (v.trans k),
    show x+partner c.n a i = x+i+motion c.n a i by unfold motion; abel,
    flip c b z n (w i)]

end Dipolar.ThermalSymmetry
