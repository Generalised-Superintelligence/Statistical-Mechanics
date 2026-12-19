module

public import Dipolar.Stencil17
public import Dipolar.WiderWeights

/-!
# A mixed-difference certificate for the crossing of widths 21 and 22
-/

@[expose] public section
open Dipolar.Stencil (weights)
open Dipolar.StencilChart (tile)
open Dipolar.StencilCover (verified box)
open Dipolar.MixedBudget (Pays)
open Dipolar.WiderWeights
namespace Dipolar.Stencil21

set_option maxHeartbeats 600000000
set_option maxRecDepth 60000

def grid21 : Stencil.Data :=
  ⟨5,
    [[672806, 146606, 47645, 47645, 47645],
     [146606, 42469, 30154, 30154, 30154],
     [47645, 30154, 19600, 19600, 19600],
     [47645, 30154, 19600, 19600, 19600],
     [47645, 30154, 19600, 19600, 19600]],
    [745056, 281619, 161776, 161776, 161776], 0⟩

theorem spectral : Pays 21 (weights grid21) := by
  have b0 := box data21 (A:=grid21) (g:=0) (by decide) (by decide)
    (show tile 576 21 0 1 2 0 1 0 grid21 weights21 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b1 := box data21 (A:=grid21) (g:=0) (by decide) (by decide)
    (show tile 576 21 1 2 2 0 1 0 grid21 weights21 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b2 := box data21 (A:=grid21) (g:=0) (by decide) (by decide)
    (show tile 672 21 2 3 2 0 2 0 grid21 weights21 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b3 := box data21 (A:=grid21) (g:=0) (by decide) (by decide)
    (show tile 672 21 2 3 2 1 2 0 grid21 weights21 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b4 := box data21 (A:=grid21) (g:=0) (by decide) (by decide)
    (show tile 672 21 3 4 2 0 2 0 grid21 weights21 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b5 := box data21 (A:=grid21) (g:=0) (by decide) (by decide)
    (show tile 672 21 3 4 2 1 2 0 grid21 weights21 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b6 := box data21 (A:=grid21) (g:=0) (by decide) (by decide)
    (show tile 576 21 0 1 2 0 1 0 grid21 weights21 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b7 := box data21 (A:=grid21) (g:=0) (by decide) (by decide)
    (show tile 576 21 1 2 2 0 1 0 grid21 weights21 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b8 := box data21 (A:=grid21) (g:=0) (by decide) (by decide)
    (show tile 672 21 2 3 2 0 2 0 grid21 weights21 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b9 := box data21 (A:=grid21) (g:=0) (by decide) (by decide)
    (show tile 672 21 2 3 2 1 2 0 grid21 weights21 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b10 := box data21 (A:=grid21) (g:=0) (by decide) (by decide)
    (show tile 672 21 3 4 2 0 2 0 grid21 weights21 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b11 := box data21 (A:=grid21) (g:=0) (by decide) (by decide)
    (show tile 672 21 3 4 2 1 2 0 grid21 weights21 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  exact verified (by decide)
    (((b0.join b1).join (b2.split b3)).join (b4.split b5))
    (((b6.join b7).join (b8.split b9)).join (b10.split b11))

end Dipolar.Stencil21
