module

public import Dipolar.Stencil6
public import Dipolar.WiderWeights

/-!
# A mixed-difference certificate for the crossing of widths 10 and 11
-/

@[expose] public section
open Dipolar.Stencil (weights)
open Dipolar.StencilChart (tile)
open Dipolar.StencilCover (verified box)
open Dipolar.MixedBudget (Pays)
open Dipolar.WiderWeights
namespace Dipolar.Stencil10

set_option maxHeartbeats 600000000
set_option maxRecDepth 60000

def grid10 : Stencil.Data :=
  ⟨4,
    [[677336, 73755, 73755, 73755],
     [73755, 72182, 72182, 72182],
     [73755, 72182, 7135, 0],
     [73755, 72182, 0, 0]],
    [670565, 361696, 119762, 109059], 0⟩

theorem spectral : Pays 10 (weights grid10) := by
  have b0 := box data10 (A:=grid10) (g:=0) (by decide) (by decide)
    (show tile 352 10 0 1 4 0 1 0 grid10 weights10 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b1 := box data10 (A:=grid10) (g:=0) (by decide) (by decide)
    (show tile 352 10 1 2 4 0 1 0 grid10 weights10 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b2 := box data10 (A:=grid10) (g:=0) (by decide) (by decide)
    (show tile 320 10 1 2 2 0 1 0 grid10 weights10 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b3 := box data10 (A:=grid10) (g:=0) (by decide) (by decide)
    (show tile 352 10 4 5 4 0 1 0 grid10 weights10 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b4 := box data10 (A:=grid10) (g:=0) (by decide) (by decide)
    (show tile 352 10 5 6 4 0 1 0 grid10 weights10 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b5 := box data10 (A:=grid10) (g:=0) (by decide) (by decide)
    (show tile 320 10 3 4 2 0 1 0 grid10 weights10 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b6 := box data10 (A:=grid10) (g:=0) (by decide) (by decide)
    (show tile 288 10 0 1 1 0 1 0 grid10 weights10 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b7 := box data10 (A:=grid10) (g:=0) (by decide) (by decide)
    (show tile 288 10 1 2 1 0 1 0 grid10 weights10 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7
  exact verified (by decide)
    (((((b0.join b1).join b2).join b3).join b4).join b5)
    (b6.join b7)

end Dipolar.Stencil10
