module

public import Dipolar.StencilCover
public import Dipolar.FiniteWeights

/-!
# A mixed-difference certificate for the crossing of widths 5 and 6
-/

@[expose] public section
open Dipolar.Stencil (weights)
open Dipolar.StencilChart (tile)
open Dipolar.StencilCover (verified box)
open Dipolar.MixedBudget (Pays)
open Dipolar.FiniteWeights
namespace Dipolar.Stencil5

set_option maxHeartbeats 600000000
set_option maxRecDepth 60000

def grid5 : Stencil.Data :=
  ⟨4,
    [[121095, 121095, 61440, 18559],
     [121095, 121095, 8534, 0],
     [61440, 8534, 0, 0],
     [18559, 0, 0, 0]],
    [523283, 380353, 78508, 18559], 613955⟩

theorem spectral : Pays 5 (weights grid5) := by
  have b0 := box data5 (A:=grid5) (g:=1265) (by decide) (by decide)
    (show tile 288 5 0 1 20 0 1 1265 grid5 weights5 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b1 := box data5 (A:=grid5) (g:=1265) (by decide) (by decide)
    (show tile 288 5 1 2 20 0 1 1265 grid5 weights5 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b2 := box data5 (A:=grid5) (g:=0) (by decide) (by decide)
    (show tile 288 5 2 3 20 0 1 0 grid5 weights5 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b3 := box data5 (A:=grid5) (g:=0) (by decide) (by decide)
    (show tile 288 5 3 5 20 0 1 0 grid5 weights5 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b4 := box data5 (A:=grid5) (g:=0) (by decide) (by decide)
    (show tile 224 5 1 2 4 0 1 0 grid5 weights5 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b5 := box data5 (A:=grid5) (g:=0) (by decide) (by decide)
    (show tile 224 5 2 3 4 0 1 0 grid5 weights5 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b6 := box data5 (A:=grid5) (g:=0) (by decide) (by decide)
    (show tile 224 5 3 4 4 0 1 0 grid5 weights5 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b7 := box data5 (A:=grid5) (g:=0) (by decide) (by decide)
    (show tile 224 5 4 5 4 0 1 0 grid5 weights5 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b8 := box data5 (A:=grid5) (g:=0) (by decide) (by decide)
    (show tile 224 5 5 6 4 0 1 0 grid5 weights5 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b9 := box data5 (A:=grid5) (g:=0) (by decide) (by decide)
    (show tile 192 5 3 4 2 0 1 0 grid5 weights5 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b10 := box data5 (A:=grid5) (g:=0) (by decide) (by decide)
    (show tile 192 5 0 1 1 0 1 0 grid5 weights5 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b11 := box data5 (A:=grid5) (g:=0) (by decide) (by decide)
    (show tile 192 5 1 2 1 0 1 0 grid5 weights5 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  exact verified (by decide)
    (((((((((b0.join b1).join b2).join b3).join b4).join b5).join b6).join b7).join b8).join b9)
    (b10.join b11)

end Dipolar.Stencil5
