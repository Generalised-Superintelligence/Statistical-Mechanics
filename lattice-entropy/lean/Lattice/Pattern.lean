module

public import Lattice.Crystal

/-!
# A finite lattice statistic and its extension by nested level sets
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise
open Lattice.Crystal
namespace Lattice.Pattern

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def hit (A : Finset G) (m : G) : ℝ := if m ∈ A then 1 else 0

def pattern (B : Finset G) (h : G → G) (A : Finset G) (m : G) :=
  B.filter fun a => m + h a ∈ A

def localValue (q : Finset G → ℝ) (B : Finset G) (h : G → G) (A : Finset G) (m : G) :=
  q (pattern B h A m) - hit A m * q B

def score (q : Finset G → ℝ) (B : Finset G) (h : G → G) (A : Finset G) :=
  ∑' m, localValue q B h A m

def pool (W A : Finset G) (m : G) : ℤ :=
  ((W.filter fun e => m + e ∈ A).card : ℤ)

def contrast (W A : Finset G) (y m : G) := pool W A (m+y) - pool W A m

def loss (W A : Finset G) (y m : G) :=
  (∑ e ∈ W, |hit A (m+e+y) - hit A (m+e)|) - |(contrast W A y m : ℝ)|

def row (q : Finset G → ℝ) (B : Finset G) (c : G → ℤ) (n : ℤ) :=
  q (B.filter fun a => n < c a) - if n < 0 then q B else 0

def cost (q : Finset G → ℝ) (B : Finset G) (c : G → ℤ) :=
  ∑' n, row q B c n

def surrogate (q : Finset G → ℝ) (B : Finset G) (h : G → G) (W A : Finset G) :=
  ∑' m, cost q B (fun a => contrast W A (h a) m)

def distance (A B : Finset G) := ∑' m, |hit A m - hit B m|

end Lattice.Pattern
