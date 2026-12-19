module

public import Dipolar.StencilCover
public import Dipolar.FiniteWeights

/-!
# A mixed-difference certificate for the crossing of widths 4 and 5
-/

@[expose] public section
open Dipolar.Stencil (weights)
open Dipolar.StencilChart (tile)
open Dipolar.StencilCover (verified box)
open Dipolar.MixedBudget (Pays)
open Dipolar.FiniteWeights
namespace Dipolar.Stencil4

set_option maxHeartbeats 600000000
set_option maxRecDepth 60000

def grid4 : Stencil.Data :=
  ⟨3,
    [[0, 101379, 0],
     [101379, 43624, 0],
     [0, 0, 0]],
    [101379, 188627, 0], 771642⟩

theorem spectral : Pays 4 (weights grid4) := by
  have b0 := box data4 (A:=grid4) (g:=2290) (by decide) (by decide)
    (show tile 256 4 0 1 20 0 1 2290 grid4 weights4 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b1 := box data4 (A:=grid4) (g:=2290) (by decide) (by decide)
    (show tile 256 4 1 2 20 0 1 2290 grid4 weights4 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b2 := box data4 (A:=grid4) (g:=2290) (by decide) (by decide)
    (show tile 256 4 2 3 20 0 1 2290 grid4 weights4 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b3 := box data4 (A:=grid4) (g:=0) (by decide) (by decide)
    (show tile 256 4 3 5 20 0 1 0 grid4 weights4 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b4 := box data4 (A:=grid4) (g:=0) (by decide) (by decide)
    (show tile 192 4 1 2 4 0 1 0 grid4 weights4 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b5 := box data4 (A:=grid4) (g:=0) (by decide) (by decide)
    (show tile 192 4 2 3 4 0 1 0 grid4 weights4 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b6 := box data4 (A:=grid4) (g:=0) (by decide) (by decide)
    (show tile 192 4 3 4 4 0 1 0 grid4 weights4 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b7 := box data4 (A:=grid4) (g:=0) (by decide) (by decide)
    (show tile 192 4 4 5 4 0 1 0 grid4 weights4 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b8 := box data4 (A:=grid4) (g:=0) (by decide) (by decide)
    (show tile 192 4 5 6 4 0 1 0 grid4 weights4 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b9 := box data4 (A:=grid4) (g:=0) (by decide) (by decide)
    (show tile 192 4 3 4 2 0 1 0 grid4 weights4 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b10 := box data4 (A:=grid4) (g:=0) (by decide) (by decide)
    (show tile 160 4 0 1 1 0 1 0 grid4 weights4 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b11 := box data4 (A:=grid4) (g:=0) (by decide) (by decide)
    (show tile 160 4 1 2 1 0 1 0 grid4 weights4 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  exact verified (by decide)
    (((((((((b0.join b1).join b2).join b3).join b4).join b5).join b6).join b7).join b8).join b9)
    (b10.join b11)

end Dipolar.Stencil4
