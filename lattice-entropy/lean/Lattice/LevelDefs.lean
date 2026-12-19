module

public import Lattice.LevelBand

/-!
# Coordinates on the regular energy band
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology UnitAddTorus
open scoped Classical Pointwise ContDiff
open Lattice.Crystal
open Lattice.LevelBand
open scoped ENNReal RealInnerProductSpace
namespace Lattice.LevelDefs

variable {d : Type*} [Fintype d] {f : E d → ℝ} {ε : ℝ}

def point (H : (E d × ℝ) → (E d × ℝ)) (x : carrier f ε) (s : ℝ) : UnitAddTorus d :=
  if |s| < ε then Angular.wrap (H (x.val,s)).1 else 0

def jac (H : (E d × ℝ) → (E d × ℝ)) (v : carrier f ε → ℝ) (x : carrier f ε) (s : ℝ) :=
  if |s| < ε then jacobian H (x.val,s) / (jacobian H (x.val,0) * v x) else 0

def outside (g : UnitAddTorus d → ℝ) (ε : ℝ) : Measure (UnitAddTorus d) :=
  (2:ℝ≥0∞)⁻¹ • volume.restrict {z | ε ≤ |g z|}

end Lattice.LevelDefs
