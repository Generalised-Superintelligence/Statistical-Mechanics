module

public import Dipolar.Stencil11
public import Dipolar.WiderWeights

/-!
# A mixed-difference certificate for the crossing of widths 15 and 16
-/

@[expose] public section
open Dipolar.Stencil (weights)
open Dipolar.StencilChart (tile)
open Dipolar.StencilCover (verified box)
open Dipolar.MixedBudget (Pays)
open Dipolar.WiderWeights
namespace Dipolar.Stencil15

set_option maxHeartbeats 600000000
set_option maxRecDepth 60000

def grid15 : Stencil.Data :=
  ⟨5,
    [[699404, 141275, 40471, 40471, 40471],
     [141275, 55405, 24379, 24379, 24379],
     [40471, 24379, 18634, 18634, 18634],
     [40471, 24379, 18634, 18634, 18634],
     [40471, 24379, 18634, 18634, 18634]],
    [713567, 260127, 147101, 147101, 147101], 0⟩

theorem spectral : Pays 15 (weights grid15) := by
  have b0 := box data15 (A:=grid15) (g:=0) (by decide) (by decide)
    (show tile 480 15 0 1 4 0 1 0 grid15 weights15 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b1 := box data15 (A:=grid15) (g:=0) (by decide) (by decide)
    (show tile 480 15 1 2 4 0 1 0 grid15 weights15 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b2 := box data15 (A:=grid15) (g:=0) (by decide) (by decide)
    (show tile 448 15 1 2 2 0 1 0 grid15 weights15 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b3 := box data15 (A:=grid15) (g:=0) (by decide) (by decide)
    (show tile 480 15 4 5 4 0 1 0 grid15 weights15 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b4 := box data15 (A:=grid15) (g:=0) (by decide) (by decide)
    (show tile 480 15 5 6 4 0 1 0 grid15 weights15 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b5 := box data15 (A:=grid15) (g:=0) (by decide) (by decide)
    (show tile 448 15 3 4 2 0 1 0 grid15 weights15 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b6 := box data15 (A:=grid15) (g:=0) (by decide) (by decide)
    (show tile 384 15 0 1 1 0 1 0 grid15 weights15 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b7 := box data15 (A:=grid15) (g:=0) (by decide) (by decide)
    (show tile 384 15 1 2 1 0 1 0 grid15 weights15 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7
  exact verified (by decide)
    (((((b0.join b1).join b2).join b3).join b4).join b5)
    (b6.join b7)

end Dipolar.Stencil15
