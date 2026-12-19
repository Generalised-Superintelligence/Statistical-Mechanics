module

public import Dipolar.Stencil8
public import Dipolar.WiderWeights

/-!
# A mixed-difference certificate for the crossing of widths 12 and 13
-/

@[expose] public section
open Dipolar.Stencil (weights)
open Dipolar.StencilChart (tile)
open Dipolar.StencilCover (verified box)
open Dipolar.MixedBudget (Pays)
open Dipolar.WiderWeights
namespace Dipolar.Stencil12

set_option maxHeartbeats 600000000
set_option maxRecDepth 60000

def grid12 : Stencil.Data :=
  ⟨5,
    [[657900, 83748, 55976, 55976, 55976],
     [83748, 49203, 49203, 44626, 39057],
     [55976, 49203, 49203, 13098, 0],
     [55976, 44626, 13098, 0, 0],
     [55976, 39057, 0, 0, 0]],
    [720566, 332247, 177191, 92261, 67045], 0⟩

theorem spectral : Pays 12 (weights grid12) := by
  have b0 := box data12 (A:=grid12) (g:=0) (by decide) (by decide)
    (show tile 416 12 0 1 4 0 1 0 grid12 weights12 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b1 := box data12 (A:=grid12) (g:=0) (by decide) (by decide)
    (show tile 416 12 1 2 4 0 1 0 grid12 weights12 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b2 := box data12 (A:=grid12) (g:=0) (by decide) (by decide)
    (show tile 352 12 1 2 2 0 1 0 grid12 weights12 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b3 := box data12 (A:=grid12) (g:=0) (by decide) (by decide)
    (show tile 416 12 4 5 4 0 1 0 grid12 weights12 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b4 := box data12 (A:=grid12) (g:=0) (by decide) (by decide)
    (show tile 416 12 5 6 4 0 1 0 grid12 weights12 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b5 := box data12 (A:=grid12) (g:=0) (by decide) (by decide)
    (show tile 352 12 3 4 2 0 1 0 grid12 weights12 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b6 := box data12 (A:=grid12) (g:=0) (by decide) (by decide)
    (show tile 320 12 0 1 1 0 1 0 grid12 weights12 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b7 := box data12 (A:=grid12) (g:=0) (by decide) (by decide)
    (show tile 320 12 1 2 1 0 1 0 grid12 weights12 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7
  exact verified (by decide)
    (((((b0.join b1).join b2).join b3).join b4).join b5)
    (b6.join b7)

end Dipolar.Stencil12
