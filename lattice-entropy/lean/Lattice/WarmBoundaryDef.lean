module

public import Lattice.WarmBoundaryIntegral
public import Lattice.WarmUBase
public import Lattice.Angular

/-! The integrated boundary functional on the unit-period torus. The
normalized Haar measure removes the momentum-volume factor, while
Angular.rotate converts the angular displacement to torus cycles. -/

@[expose] public section
noncomputable section
open MeasureTheory Set UnitAddTorus
open scoped Classical Lattice.Symbol Lattice.Angular
open Continuum.Directions Continuum.GraphWindow Continuum.GraphWeights
open Lattice.Atoms
namespace Lattice.WarmBoundary

variable {d : Type*} [Fintype d]

def density (a : UnitAddTorus d → ℝ) (f : ℝ → ℝ) (y : Sphere (EuclideanSpace ℝ d)) (t : ℝ) : ℝ :=
  (∫ x, WarmU.U f (a x) (a (x+Angular.rotate (t • (y : EuclideanSpace ℝ d)))))/(4*Real.pi*t^2)

def directional (a : UnitAddTorus d → ℝ) (f : ℝ → ℝ) (y : Sphere (EuclideanSpace ℝ d)) : ℝ :=
  ∫ t : ℝ, density a f y t

def B {D : Set (d → ℝ)} {S : Finset (Patch (region D))} (a : UnitAddTorus d → ℝ)
    (f : ℝ → ℝ) (A : Partition S) : ℝ :=
  ∫ y, directional a f y ∂Continuum.GraphArea.area A

end Lattice.WarmBoundary
