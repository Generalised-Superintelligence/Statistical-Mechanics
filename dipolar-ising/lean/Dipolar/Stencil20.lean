module

public import Dipolar.Stencil16
public import Dipolar.WiderWeights

/-!
# A mixed-difference certificate for the crossing of widths 20 and 21
-/

@[expose] public section
open Dipolar.Stencil (weights)
open Dipolar.StencilChart (tile)
open Dipolar.StencilCover (verified box)
open Dipolar.MixedBudget (Pays)
open Dipolar.WiderWeights
namespace Dipolar.Stencil20

set_option maxHeartbeats 600000000
set_option maxRecDepth 60000

def grid20 : Stencil.Data :=
  ⟨5,
    [[690137, 128830, 48693, 48693, 48693],
     [128830, 61027, 27409, 27409, 27409],
     [48693, 27409, 19677, 19677, 19677],
     [48693, 27409, 19677, 19677, 19677],
     [48693, 27409, 19677, 19677, 19677]],
    [741710, 276191, 159979, 159979, 159979], 0⟩

theorem spectral : Pays 20 (weights grid20) := by
  have b0 := box data20 (A:=grid20) (g:=0) (by decide) (by decide)
    (show tile 544 20 0 1 2 0 1 0 grid20 weights20 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b1 := box data20 (A:=grid20) (g:=0) (by decide) (by decide)
    (show tile 544 20 1 2 2 0 1 0 grid20 weights20 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b2 := box data20 (A:=grid20) (g:=0) (by decide) (by decide)
    (show tile 640 20 2 3 2 0 2 0 grid20 weights20 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b3 := box data20 (A:=grid20) (g:=0) (by decide) (by decide)
    (show tile 640 20 2 3 2 1 2 0 grid20 weights20 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b4 := box data20 (A:=grid20) (g:=0) (by decide) (by decide)
    (show tile 640 20 3 4 2 0 2 0 grid20 weights20 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b5 := box data20 (A:=grid20) (g:=0) (by decide) (by decide)
    (show tile 640 20 3 4 2 1 2 0 grid20 weights20 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b6 := box data20 (A:=grid20) (g:=0) (by decide) (by decide)
    (show tile 544 20 0 1 2 0 1 0 grid20 weights20 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b7 := box data20 (A:=grid20) (g:=0) (by decide) (by decide)
    (show tile 544 20 1 2 2 0 1 0 grid20 weights20 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b8 := box data20 (A:=grid20) (g:=0) (by decide) (by decide)
    (show tile 640 20 2 3 2 0 2 0 grid20 weights20 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b9 := box data20 (A:=grid20) (g:=0) (by decide) (by decide)
    (show tile 640 20 2 3 2 1 2 0 grid20 weights20 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b10 := box data20 (A:=grid20) (g:=0) (by decide) (by decide)
    (show tile 640 20 3 4 2 0 2 0 grid20 weights20 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b11 := box data20 (A:=grid20) (g:=0) (by decide) (by decide)
    (show tile 640 20 3 4 2 1 2 0 grid20 weights20 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  exact verified (by decide)
    (((b0.join b1).join (b2.split b3)).join (b4.split b5))
    (((b6.join b7).join (b8.split b9)).join (b10.split b11))

end Dipolar.Stencil20
