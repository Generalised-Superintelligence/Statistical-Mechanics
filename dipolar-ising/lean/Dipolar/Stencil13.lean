module

public import Dipolar.Stencil9
public import Dipolar.WiderWeights

/-!
# A mixed-difference certificate for the crossing of widths 13 and 14
-/

@[expose] public section
open Dipolar.Stencil (weights)
open Dipolar.StencilChart (tile)
open Dipolar.StencilCover (verified box)
open Dipolar.MixedBudget (Pays)
open Dipolar.WiderWeights
namespace Dipolar.Stencil13

set_option maxHeartbeats 600000000
set_option maxRecDepth 60000

def grid13 : Stencil.Data :=
  ⟨5,
    [[670521, 80734, 53464, 53464, 53464],
     [80734, 36650, 36650, 36650, 36650],
     [53464, 36650, 19723, 19723, 19723],
     [53464, 36650, 19723, 11757, 7115],
     [53464, 36650, 19723, 7115, 0]],
    [710046, 278592, 171858, 130710, 107196], 0⟩

theorem spectral : Pays 13 (weights grid13) := by
  have b0 := box data13 (A:=grid13) (g:=0) (by decide) (by decide)
    (show tile 448 13 0 1 4 0 1 0 grid13 weights13 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b1 := box data13 (A:=grid13) (g:=0) (by decide) (by decide)
    (show tile 448 13 1 2 4 0 1 0 grid13 weights13 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b2 := box data13 (A:=grid13) (g:=0) (by decide) (by decide)
    (show tile 384 13 1 2 2 0 1 0 grid13 weights13 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b3 := box data13 (A:=grid13) (g:=0) (by decide) (by decide)
    (show tile 448 13 4 5 4 0 1 0 grid13 weights13 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b4 := box data13 (A:=grid13) (g:=0) (by decide) (by decide)
    (show tile 448 13 5 6 4 0 1 0 grid13 weights13 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b5 := box data13 (A:=grid13) (g:=0) (by decide) (by decide)
    (show tile 384 13 3 4 2 0 1 0 grid13 weights13 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b6 := box data13 (A:=grid13) (g:=0) (by decide) (by decide)
    (show tile 320 13 0 1 1 0 1 0 grid13 weights13 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b7 := box data13 (A:=grid13) (g:=0) (by decide) (by decide)
    (show tile 320 13 1 2 1 0 1 0 grid13 weights13 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7
  exact verified (by decide)
    (((((b0.join b1).join b2).join b3).join b4).join b5)
    (b6.join b7)

end Dipolar.Stencil13
