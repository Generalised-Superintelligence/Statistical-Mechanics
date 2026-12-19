module

public import Dipolar.UniformCost

/-!
# A uniform approximation by a single finite square

Deleting the exterior of a square costs a tail of a single summable
function, including when the inverse temperature varies. Once the
cutoff exceeds the area of the remaining square, its law is unchanged.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Dipolar.PlaneKernel Dipolar.GibbsEnergy Dipolar.LabelSlope
open Dipolar.SpinCutoff Dipolar.CellHamiltonian Dipolar.ThermalInput
open Dipolar.SpinProbe Dipolar.CenteredSquares Dipolar.ExpandingSquares
open Thermal Thermal.SquareSignal Thermal.Pure Thermal.Mixing
open Thermal.KernelMixing Thermal.SpatialCharge
open scoped Classical
namespace Dipolar.UniformDeletion

variable {O : OrbitPair} {β w : ℝ} {z : ℕ → ℝ}
variable {c : O.Setup} {v : 0 < β}
variable {H M : Site → Site → ℝ} {a b : ℝ} {T : Finset Plane} {g : Test Plane}

def Good (c : O.Setup) (β w : ℝ) :=
  ∃ v : 0 < β, CellTest.Estimates (tables c v.le) ∧
    ∃ z, TunedStrip.Roots (CellTest.data (tables c v.le)) z w

def Dominates (c : O.Setup) (β : ℝ) (H M : Site → Site → ℝ) :=
  UniformCost.hard c β ≤ H ∧ UniformCost.soft c β ≤ M

theorem remove (p : Feedback.Small H M a b) (e : Dominates c β H M)
    (u : Good c β w) (q : O.Label) (D A : Finset Site) (n : ℕ)
    (hg : LocalOn T g) :
    |means (law (weights c β w) q (n+1) D) g -
      means (law (weights c β w) q (n+1) (D \ A)) g| ≤
    2*‖g‖ * ∑ i ∈ A, ∑ j ∈ sites T, (Feedback.solution H M).1 i j := by
  obtain ⟨v,s,z,r⟩ := u
  obtain ⟨R,f,l⟩ := CellMixing.realize s r q D n
  let P := weights c β w
  let G := CellGas.model P q R (n+1)
  have m := StaticField.absent (fields c v.le w).main (CellChannels.short (fields c v.le w))
    (tables c v.le).m G (CellGas.mark P) D
  have d := SpatialCharge.spatial (sites T) p (UniformCost.enlarge l e.1 e.2)
    (show 0 ≤ 2*‖g‖ by positivity)
  rw [SpinProbe.mean f,SpinProbe.mean (sdiff_subset.trans f),mul_sum]
  exact SpatialDeletion.remove d m (oscillation hg P) A

theorem stable (c : O.Setup) (β w : ℝ) (q : O.Label) (p : Plane) {R k : ℕ}
    (d : (region p R).card+1 ≤ k) (g : Test Plane) :
    means (law (weights c β w) q k (region p R)) g = means (sequence c β w q p R) g := by
  let P := weights c β w
  have r := (congrArg Nat.succ (SquareLaws.area p R)).le
  have s : (SpinMotion.table P k q (region p R)).states =
      (SpinMotion.table P ((2*R+1)^2+1) q (region p R)).states := by
    ext x
    rw [SquareLaws.entry d,SquareLaws.entry r]
  rw [ExpandingSquares.sequence,SquareLaws.mean,SquareLaws.mean,CellExpectation.average,CellExpectation.average,s]
  rfl

theorem far (p : Feedback.Small H M a b) (hg : LocalOn T g) {ε : ℝ} (pos : 0 < ε) :
    ∃ A : Finset Site, ∀ {β w : ℝ}, Dominates c β H M → Good c β w →
    ∀ (q : O.Label) (o : Plane) (R N : ℕ), A ⊆ region o R → region o R ⊆ region 0 N →
    |means (sequence c β w q 0 N) g - means (sequence c β w q o R) g| ≤ ε := by
  have l : Summable (fun i => 2*‖g‖ * ∑ j ∈ sites T, (Feedback.solution H M).1 i j) :=
    (summable_sum fun j _ => MatrixMass.rows (MatrixMass.transpose (Feedback.finite p).1) j).mul_left _
  obtain ⟨A,f⟩ := summable_iff_vanishing_norm.mp l ε pos
  refine ⟨A,?_⟩
  intro β w e u q o R N x y
  have d := remove p e u q (region 0 N) (region 0 N \ region o R) ((2*N+1)^2) hg
  rw [show region 0 N \ (region 0 N \ region o R) = region o R by
    apply Finset.ext; intro i; rw [Finset.mem_sdiff,Finset.mem_sdiff]; specialize @y i; tauto,
    stable c β w q o ((Nat.succ_le_succ (card_le_card y)).trans
      (congrArg Nat.succ (SquareLaws.area 0 N)).le),mul_sum] at d
  exact d.trans ((le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]
    exact (f _ (disjoint_left.mpr fun i m h => (mem_sdiff.mp m).2 (x h))).le))

end Dipolar.UniformDeletion
