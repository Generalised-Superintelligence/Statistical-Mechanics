module

public import Dipolar.Stencil15
public import Dipolar.WiderWeights

/-!
# A mixed-difference certificate for the crossing of widths 19 and 20
-/

@[expose] public section
open Dipolar.Stencil (weights)
open Dipolar.StencilChart (tile)
open Dipolar.StencilCover (verified box)
open Dipolar.MixedBudget (Pays)
open Dipolar.WiderWeights
namespace Dipolar.Stencil19

set_option maxHeartbeats 600000000
set_option maxRecDepth 60000

def grid19 : Stencil.Data :=
  ⟨5,
    [[698446, 127675, 46864, 46864, 46864],
     [127675, 54618, 29562, 29562, 29562],
     [46864, 29562, 18880, 18880, 18880],
     [46864, 29562, 18880, 18880, 18880],
     [46864, 29562, 18880, 18880, 18880]],
    [734650, 281046, 156834, 156834, 156834], 0⟩

theorem spectral : Pays 19 (weights grid19) := by
  have b0 := box data19 (A:=grid19) (g:=0) (by decide) (by decide)
    (show tile 512 19 0 1 2 0 1 0 grid19 weights19 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b1 := box data19 (A:=grid19) (g:=0) (by decide) (by decide)
    (show tile 512 19 1 2 2 0 1 0 grid19 weights19 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b2 := box data19 (A:=grid19) (g:=0) (by decide) (by decide)
    (show tile 608 19 2 3 2 0 2 0 grid19 weights19 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b3 := box data19 (A:=grid19) (g:=0) (by decide) (by decide)
    (show tile 608 19 2 3 2 1 2 0 grid19 weights19 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b4 := box data19 (A:=grid19) (g:=0) (by decide) (by decide)
    (show tile 608 19 3 4 2 0 2 0 grid19 weights19 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b5 := box data19 (A:=grid19) (g:=0) (by decide) (by decide)
    (show tile 608 19 3 4 2 1 2 0 grid19 weights19 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b6 := box data19 (A:=grid19) (g:=0) (by decide) (by decide)
    (show tile 512 19 0 1 2 0 1 0 grid19 weights19 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b7 := box data19 (A:=grid19) (g:=0) (by decide) (by decide)
    (show tile 512 19 1 2 2 0 1 0 grid19 weights19 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b8 := box data19 (A:=grid19) (g:=0) (by decide) (by decide)
    (show tile 608 19 2 3 2 0 2 0 grid19 weights19 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b9 := box data19 (A:=grid19) (g:=0) (by decide) (by decide)
    (show tile 608 19 2 3 2 1 2 0 grid19 weights19 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b10 := box data19 (A:=grid19) (g:=0) (by decide) (by decide)
    (show tile 608 19 3 4 2 0 2 0 grid19 weights19 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b11 := box data19 (A:=grid19) (g:=0) (by decide) (by decide)
    (show tile 608 19 3 4 2 1 2 0 grid19 weights19 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  exact verified (by decide)
    (((b0.join b1).join (b2.split b3)).join (b4.split b5))
    (((b6.join b7).join (b8.split b9)).join (b10.split b11))

end Dipolar.Stencil19
