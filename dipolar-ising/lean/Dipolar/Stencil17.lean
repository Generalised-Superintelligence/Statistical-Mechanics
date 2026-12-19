module

public import Dipolar.Stencil13
public import Dipolar.WiderWeights

/-!
# A mixed-difference certificate for the crossing of widths 17 and 18
-/

@[expose] public section
open Dipolar.Stencil (weights)
open Dipolar.StencilChart (tile)
open Dipolar.StencilCover (verified box)
open Dipolar.MixedBudget (Pays)
open Dipolar.WiderWeights
namespace Dipolar.Stencil17

set_option maxHeartbeats 600000000
set_option maxRecDepth 60000

def grid17 : Stencil.Data :=
  ⟨5,
    [[695934, 135517, 45444, 45444, 45444],
     [135517, 48660, 25184, 25184, 25184],
     [45444, 25184, 19369, 19369, 19369],
     [45444, 25184, 19369, 19369, 19369],
     [45444, 25184, 19369, 19369, 19369]],
    [733426, 254930, 154435, 154435, 154435], 0⟩

theorem spectral : Pays 17 (weights grid17) := by
  have b0 := box data17 (A:=grid17) (g:=0) (by decide) (by decide)
    (show tile 480 17 0 1 2 0 1 0 grid17 weights17 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b1 := box data17 (A:=grid17) (g:=0) (by decide) (by decide)
    (show tile 480 17 1 2 2 0 1 0 grid17 weights17 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b2 := box data17 (A:=grid17) (g:=0) (by decide) (by decide)
    (show tile 544 17 2 3 2 0 2 0 grid17 weights17 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b3 := box data17 (A:=grid17) (g:=0) (by decide) (by decide)
    (show tile 544 17 2 3 2 1 2 0 grid17 weights17 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b4 := box data17 (A:=grid17) (g:=0) (by decide) (by decide)
    (show tile 544 17 3 4 2 0 2 0 grid17 weights17 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b5 := box data17 (A:=grid17) (g:=0) (by decide) (by decide)
    (show tile 544 17 3 4 2 1 2 0 grid17 weights17 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b6 := box data17 (A:=grid17) (g:=0) (by decide) (by decide)
    (show tile 480 17 0 1 2 0 1 0 grid17 weights17 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b7 := box data17 (A:=grid17) (g:=0) (by decide) (by decide)
    (show tile 480 17 1 2 2 0 1 0 grid17 weights17 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b8 := box data17 (A:=grid17) (g:=0) (by decide) (by decide)
    (show tile 544 17 2 3 2 0 2 0 grid17 weights17 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b9 := box data17 (A:=grid17) (g:=0) (by decide) (by decide)
    (show tile 544 17 2 3 2 1 2 0 grid17 weights17 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b10 := box data17 (A:=grid17) (g:=0) (by decide) (by decide)
    (show tile 544 17 3 4 2 0 2 0 grid17 weights17 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b11 := box data17 (A:=grid17) (g:=0) (by decide) (by decide)
    (show tile 544 17 3 4 2 1 2 0 grid17 weights17 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  exact verified (by decide)
    (((b0.join b1).join (b2.split b3)).join (b4.split b5))
    (((b6.join b7).join (b8.split b9)).join (b10.split b11))

end Dipolar.Stencil17
