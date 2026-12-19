module

public import Dipolar.Stencil4
public import Dipolar.FiniteWeights

/-!
# A mixed-difference certificate for the crossing of widths 8 and 9
-/

@[expose] public section
open Dipolar.Stencil (weights)
open Dipolar.StencilChart (tile)
open Dipolar.StencilCover (verified box)
open Dipolar.MixedBudget (Pays)
open Dipolar.FiniteWeights
namespace Dipolar.Stencil8

set_option maxHeartbeats 600000000
set_option maxRecDepth 60000

def grid8 : Stencil.Data :=
  ⟨4,
    [[647560, 82749, 75507, 77778],
     [82749, 42107, 75507, 66454],
     [75507, 75507, 619, 0],
     [77778, 66454, 0, 0]],
    [1119628, 450885, 227759, 210686], 0⟩

theorem spectral : Pays 8 (weights grid8) := by
  have b0 := box data8 (A:=grid8) (g:=346) (by decide) (by decide)
    (show tile 384 8 0 1 20 0 1 346 grid8 weights8 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b1 := box data8 (A:=grid8) (g:=0) (by decide) (by decide)
    (show tile 384 8 1 5 20 0 1 0 grid8 weights8 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b2 := box data8 (A:=grid8) (g:=0) (by decide) (by decide)
    (show tile 320 8 1 2 4 0 1 0 grid8 weights8 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b3 := box data8 (A:=grid8) (g:=0) (by decide) (by decide)
    (show tile 288 8 1 2 2 0 1 0 grid8 weights8 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b4 := box data8 (A:=grid8) (g:=0) (by decide) (by decide)
    (show tile 320 8 4 5 4 0 1 0 grid8 weights8 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b5 := box data8 (A:=grid8) (g:=0) (by decide) (by decide)
    (show tile 320 8 5 6 4 0 1 0 grid8 weights8 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b6 := box data8 (A:=grid8) (g:=0) (by decide) (by decide)
    (show tile 288 8 3 4 2 0 1 0 grid8 weights8 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b7 := box data8 (A:=grid8) (g:=0) (by decide) (by decide)
    (show tile 256 8 0 1 1 0 1 0 grid8 weights8 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b8 := box data8 (A:=grid8) (g:=0) (by decide) (by decide)
    (show tile 256 8 1 2 1 0 1 0 grid8 weights8 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8
  exact verified (by decide)
    ((((((b0.join b1).join b2).join b3).join b4).join b5).join b6)
    (b7.join b8)

end Dipolar.Stencil8
