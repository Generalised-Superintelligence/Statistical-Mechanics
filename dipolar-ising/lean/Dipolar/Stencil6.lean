module

public import Dipolar.StencilCover
public import Dipolar.FiniteWeights

/-!
# A mixed-difference certificate for the crossing of widths 6 and 7
-/

@[expose] public section
open Dipolar.Stencil (weights)
open Dipolar.StencilChart (tile)
open Dipolar.StencilCover (verified box)
open Dipolar.MixedBudget (Pays)
open Dipolar.FiniteWeights
namespace Dipolar.Stencil6

set_option maxHeartbeats 600000000
set_option maxRecDepth 60000

def grid6 : Stencil.Data :=
  ⟨4,
    [[648529, 151362, 85124, 66592],
     [151362, 117550, 23253, 0],
     [85124, 23253, 0, 0],
     [66592, 0, 0, 0]],
    [1254685, 432968, 131630, 66592], 0⟩

theorem spectral : Pays 6 (weights grid6) := by
  have b0 := box data6 (A:=grid6) (g:=770) (by decide) (by decide)
    (show tile 288 6 0 1 12 0 1 770 grid6 weights6 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b1 := box data6 (A:=grid6) (g:=0) (by decide) (by decide)
    (show tile 288 6 1 3 12 0 1 0 grid6 weights6 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b2 := box data6 (A:=grid6) (g:=0) (by decide) (by decide)
    (show tile 256 6 1 2 4 0 1 0 grid6 weights6 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b3 := box data6 (A:=grid6) (g:=0) (by decide) (by decide)
    (show tile 224 6 1 2 2 0 1 0 grid6 weights6 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b4 := box data6 (A:=grid6) (g:=0) (by decide) (by decide)
    (show tile 256 6 4 5 4 0 1 0 grid6 weights6 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b5 := box data6 (A:=grid6) (g:=0) (by decide) (by decide)
    (show tile 256 6 5 6 4 0 1 0 grid6 weights6 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b6 := box data6 (A:=grid6) (g:=0) (by decide) (by decide)
    (show tile 224 6 3 4 2 0 1 0 grid6 weights6 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b7 := box data6 (A:=grid6) (g:=0) (by decide) (by decide)
    (show tile 192 6 0 1 1 0 1 0 grid6 weights6 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b8 := box data6 (A:=grid6) (g:=0) (by decide) (by decide)
    (show tile 192 6 1 2 1 0 1 0 grid6 weights6 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8
  exact verified (by decide)
    ((((((b0.join b1).join b2).join b3).join b4).join b5).join b6)
    (b7.join b8)

end Dipolar.Stencil6
