module

public import Lattice.Angular
public import Lattice.FermiDirac
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Exchanging a prescribed energy with the energy of a point
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology UnitAddTorus
open scoped Classical Pointwise ContDiff
open Lattice.Crystal
namespace Lattice.LevelBand

abbrev E (d : Type*) := d → ℝ

variable {d : Type*} [Fintype d]

def band (f : E d → ℝ) (ε : ℝ) : Set (E d × ℝ) :=
  {p | |f p.1| < ε ∧ |p.2| < ε}

def Periodic (f : E d → ℝ) := ∀ x m, f (x + latticeCast m) = f x

def Equivariant (H : (E d × ℝ) → (E d × ℝ)) :=
  ∀ p m, H (p + (latticeCast m, 0)) = H p + (latticeCast m, 0)

def flip (p : E d × ℝ) := (p.1, -p.2)

def jacobian (H : (E d × ℝ) → (E d × ℝ)) (p : E d × ℝ) :=
  |(fderiv ℝ H p).toLinearMap.det|

abbrev carrier (f : E d → ℝ) (ε : ℝ) := {p : E d // p ∈ unitCell ∧ |f p| < ε}

structure Swap (f : E d → ℝ) (ε : ℝ) (H : (E d × ℝ) → (E d × ℝ)) : Prop where
  positive : 0 < ε
  periodic : Periodic f
  equivariant : ∀ p ∈ band f (2*ε), ∀ m,
    H (p + (latticeCast m, 0)) = H p + (latticeCast m, 0)
  smooth : ∀ p ∈ band f (2*ε), ContDiffAt ℝ ∞ H p
  involutive : ∀ p ∈ band f (2*ε), H (H p) = p
  first : ∀ p ∈ band f (2*ε), f (H p).1 = p.2
  second : ∀ p ∈ band f (2*ε), (H p).2 = f p.1

end Lattice.LevelBand
