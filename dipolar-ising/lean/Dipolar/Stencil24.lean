module

public import Dipolar.Stencil20
public import Dipolar.LateWeights

/-!
# A mixed-difference certificate for the crossing of widths 24 and 25
-/

@[expose] public section
open Dipolar.Stencil (weights)
open Dipolar.StencilChart (tile)
open Dipolar.StencilCover (verified box)
open Dipolar.MixedBudget (Pays)
open Dipolar.LateWeights
namespace Dipolar.Stencil24

set_option maxHeartbeats 600000000
set_option maxRecDepth 60000

def grid24 : Stencil.Data :=
  ⟨5,
    [[703796, 133364, 46758, 46758, 46758],
     [133364, 57266, 28396, 28396, 28396],
     [46758, 28396, 20297, 20297, 20297],
     [46758, 28396, 20297, 20297, 20297],
     [46758, 28396, 20297, 20297, 20297]],
    [612648, 235459, 138845, 138845, 138845], 0⟩

theorem spectral : Pays 24 (weights grid24) := by
  have b0 := box data24 (A:=grid24) (g:=0) (by decide) (by decide)
    (show tile 640 24 0 1 2 0 1 0 grid24 weights24 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b1 := box data24 (A:=grid24) (g:=0) (by decide) (by decide)
    (show tile 640 24 1 2 2 0 1 0 grid24 weights24 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b2 := box data24 (A:=grid24) (g:=0) (by decide) (by decide)
    (show tile 736 24 2 3 2 0 2 0 grid24 weights24 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b3 := box data24 (A:=grid24) (g:=0) (by decide) (by decide)
    (show tile 736 24 2 3 2 1 2 0 grid24 weights24 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b4 := box data24 (A:=grid24) (g:=0) (by decide) (by decide)
    (show tile 736 24 3 4 2 0 2 0 grid24 weights24 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b5 := box data24 (A:=grid24) (g:=0) (by decide) (by decide)
    (show tile 736 24 3 4 2 1 2 0 grid24 weights24 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b6 := box data24 (A:=grid24) (g:=0) (by decide) (by decide)
    (show tile 640 24 0 1 2 0 1 0 grid24 weights24 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b7 := box data24 (A:=grid24) (g:=0) (by decide) (by decide)
    (show tile 640 24 1 2 2 0 1 0 grid24 weights24 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b8 := box data24 (A:=grid24) (g:=0) (by decide) (by decide)
    (show tile 736 24 2 3 2 0 2 0 grid24 weights24 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b9 := box data24 (A:=grid24) (g:=0) (by decide) (by decide)
    (show tile 736 24 2 3 2 1 2 0 grid24 weights24 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b10 := box data24 (A:=grid24) (g:=0) (by decide) (by decide)
    (show tile 736 24 3 4 2 0 2 0 grid24 weights24 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b11 := box data24 (A:=grid24) (g:=0) (by decide) (by decide)
    (show tile 736 24 3 4 2 1 2 0 grid24 weights24 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  exact verified (by decide)
    (((b0.join b1).join (b2.split b3)).join (b4.split b5))
    (((b6.join b7).join (b8.split b9)).join (b10.split b11))

end Dipolar.Stencil24
