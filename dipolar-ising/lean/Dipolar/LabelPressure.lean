module

public import Dipolar.LabelMotion
public import Dipolar.SpinRates

/-!
# Period and label comparisons for the restricted partition functions
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.LabelSlope Dipolar.SpinCutoff
open Dipolar.ThermalInput Dipolar.LabelMotion Dipolar.SquareMotion
open Dipolar.CellHamiltonian Dipolar.SpinMotion Dipolar.StripStep
open Dipolar.BinaryEnergy Dipolar.EdgeBoundary
open scoped Classical

namespace Dipolar.LabelPressure

variable {A : OrbitPair} (c : A.Setup) {β : ℝ}
variable (b : 0 < β) (z : ℝ) (n : ℕ) (q : A.Label)

theorem periodic :
    EntropySurface.periodic (fun D => U (CellTest.data (tables c b.le)) n z q D 0) (c.n+1) := by
  intro D a w
  rw [← LabelMotion.carry D a false]
  exact logs c.data.symmetric (physical_energy c b z)
    (q := q) (a := q) (LabelMotion.period c q a w) n D

theorem same (D : Finset Site) :
    ∃ F : Finset Site, F.card = D.card ∧ perimeter F = perimeter D ∧
      U (CellTest.data (tables c b.le)) n z q D 0 =
      U (CellTest.data (tables c b.le)) n z (A.rep c.data.sep (A.kind q)) F 0 := by
  obtain ⟨g,e⟩ := c.data.generates q
  have w : act (reverse g) q.val = (A.rep c.data.sep (A.kind q)).val := by
    rw [← e,SquareMotion.recover]
  exact ⟨_,GridMotion.count _ D,boundary (reverse g) D,
    (logs c.data.symmetric (physical_energy c b z)
      (q := q) (a := A.rep c.data.sep (A.kind q)) w n D).symm⟩

end Dipolar.LabelPressure
