module

public import Lattice.LayerSchur

/-!
# The first variation after eliminating an infinite set of lattice sites
-/

@[expose] public section
noncomputable section
open scoped InnerProductSpace Classical
open Lattice.LayerSchur Lattice.LayerFactor
namespace Lattice.LayerResponse

variable {G : Type*}

def middle (P A : Operator G) : Operator G :=
  P * Ring.inverse (diagonal P A) * P

def tangent (P A D : Operator G) : Operator G :=
  let R := middle P A
  D - D * R * A + A * R * D * R * A - A * R * D

def entry (A : Operator G) (i j : G) := ⟪point i, A (point j)⟫_ℂ

def restrict (E : Finset G) (A : Operator G) : Matrix E E ℂ :=
  fun i j => entry A i.1 j.1

theorem formula (P A : Operator G) :
    Schur P A = A - A * middle P A * A := by
  simp only [Schur,middle,mul_assoc]

end Lattice.LayerResponse
