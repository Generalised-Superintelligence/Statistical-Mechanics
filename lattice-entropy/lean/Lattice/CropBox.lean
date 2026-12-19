module

public import Lattice.PatternSupport
public import Lattice.Rescale
public import Continuum.WidthChange

/-!
# Integer boxes and normalized differences in every side length
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise
open Lattice.Crystal
open Lattice.Pattern
open Continuum.WidthOperator Continuum.WidthChange
open Lattice.Rescale (areaInv)
namespace Lattice.CropBox

abbrev Grid (d : Type*) := d → ℤ

variable {d : Type*} [Fintype d]

def box (w : d → ℝ) : Finset (Grid d) :=
  Fintype.piFinset fun i => Finset.Ico (0:ℤ) ⌊w i⌋

def rect (r : ℕ) (w : d → ℝ) := box ((r:ℝ) • w)

def value (q : Finset (Grid d) → ℝ) (A : Finset (Grid d)) (r : ℕ) (w : d → ℝ) :=
  score q (rect r w) id A / (r:ℝ)^Fintype.card d

def estimate (q : Finset (Grid d) → ℝ) (A : Finset (Grid d)) (r : ℕ) :=
  applyAll (value q A r)

def Invariant (q : Finset (Grid d) → ℝ) : Prop :=
  ∀ A m, q (Finset.image (fun n => n+m) A) = q A

def Subextensive (q : Finset (Grid d) → ℝ) : Prop :=
  ∀ w, Valid w → Tendsto (fun r : ℕ => q (rect r w)/(r:ℝ)^Fintype.card d) atTop (𝓝 0)

def mixed (q : Finset (Grid d) → ℝ) (X Y Z : Finset (Grid d)) :=
  (q (X ∪ Y ∪ Z) + q Z) - (q (X ∪ Z) + q (Y ∪ Z))

end Lattice.CropBox
