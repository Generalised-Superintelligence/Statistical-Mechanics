module

public import Dipolar.Stencil7
public import Dipolar.WiderWeights

/-!
# A mixed-difference certificate for the crossing of widths 11 and 12
-/

@[expose] public section
open Dipolar.Stencil (weights)
open Dipolar.StencilChart (tile)
open Dipolar.StencilCover (verified box)
open Dipolar.MixedBudget (Pays)
open Dipolar.WiderWeights
namespace Dipolar.Stencil11

set_option maxHeartbeats 600000000
set_option maxRecDepth 60000

def grid11 : Stencil.Data :=
  ⟨5,
    [[639549, 107146, 58005, 58005, 58005],
     [107146, 59485, 58005, 47846, 21154],
     [58005, 58005, 53767, 0, 0],
     [58005, 47846, 0, 0, 0],
     [58005, 21154, 0, 0, 0]],
    [745948, 338065, 167658, 76848, 50156], 0⟩

theorem spectral : Pays 11 (weights grid11) := by
  have b0 := box data11 (A:=grid11) (g:=0) (by decide) (by decide)
    (show tile 384 11 0 1 4 0 1 0 grid11 weights11 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b1 := box data11 (A:=grid11) (g:=0) (by decide) (by decide)
    (show tile 384 11 1 2 4 0 1 0 grid11 weights11 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b2 := box data11 (A:=grid11) (g:=0) (by decide) (by decide)
    (show tile 352 11 1 2 2 0 1 0 grid11 weights11 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b3 := box data11 (A:=grid11) (g:=0) (by decide) (by decide)
    (show tile 384 11 4 5 4 0 1 0 grid11 weights11 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b4 := box data11 (A:=grid11) (g:=0) (by decide) (by decide)
    (show tile 384 11 5 6 4 0 1 0 grid11 weights11 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b5 := box data11 (A:=grid11) (g:=0) (by decide) (by decide)
    (show tile 352 11 3 4 2 0 1 0 grid11 weights11 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b6 := box data11 (A:=grid11) (g:=0) (by decide) (by decide)
    (show tile 288 11 0 1 1 0 1 0 grid11 weights11 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b7 := box data11 (A:=grid11) (g:=0) (by decide) (by decide)
    (show tile 288 11 1 2 1 0 1 0 grid11 weights11 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7
  exact verified (by decide)
    (((((b0.join b1).join b2).join b3).join b4).join b5)
    (b6.join b7)

end Dipolar.Stencil11
