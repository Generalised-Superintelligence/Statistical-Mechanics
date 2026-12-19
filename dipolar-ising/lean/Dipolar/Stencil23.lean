module

public import Dipolar.Stencil19
public import Dipolar.LateWeights

/-!
# A mixed-difference certificate for the crossing of widths 23 and 24
-/

@[expose] public section
open Dipolar.Stencil (weights)
open Dipolar.StencilChart (tile)
open Dipolar.StencilCover (verified box)
open Dipolar.MixedBudget (Pays)
open Dipolar.LateWeights
namespace Dipolar.Stencil23

set_option maxHeartbeats 600000000
set_option maxRecDepth 60000

def grid23 : Stencil.Data :=
  ⟨5,
    [[697308, 130363, 48618, 48618, 48618],
     [130363, 55792, 29132, 29132, 29132],
     [48618, 29132, 20016, 20016, 20016],
     [48618, 29132, 20016, 20016, 20016],
     [48618, 29132, 20016, 20016, 20016]],
    [746416, 281199, 163529, 163529, 163529], 0⟩

theorem spectral : Pays 23 (weights grid23) := by
  have b0 := box data23 (A:=grid23) (g:=0) (by decide) (by decide)
    (show tile 608 23 0 1 2 0 1 0 grid23 weights23 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b1 := box data23 (A:=grid23) (g:=0) (by decide) (by decide)
    (show tile 608 23 1 2 2 0 1 0 grid23 weights23 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b2 := box data23 (A:=grid23) (g:=0) (by decide) (by decide)
    (show tile 704 23 2 3 2 0 2 0 grid23 weights23 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b3 := box data23 (A:=grid23) (g:=0) (by decide) (by decide)
    (show tile 704 23 2 3 2 1 2 0 grid23 weights23 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b4 := box data23 (A:=grid23) (g:=0) (by decide) (by decide)
    (show tile 704 23 3 4 2 0 2 0 grid23 weights23 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b5 := box data23 (A:=grid23) (g:=0) (by decide) (by decide)
    (show tile 704 23 3 4 2 1 2 0 grid23 weights23 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b6 := box data23 (A:=grid23) (g:=0) (by decide) (by decide)
    (show tile 608 23 0 1 2 0 1 0 grid23 weights23 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b7 := box data23 (A:=grid23) (g:=0) (by decide) (by decide)
    (show tile 608 23 1 2 2 0 1 0 grid23 weights23 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b8 := box data23 (A:=grid23) (g:=0) (by decide) (by decide)
    (show tile 704 23 2 3 2 0 2 0 grid23 weights23 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b9 := box data23 (A:=grid23) (g:=0) (by decide) (by decide)
    (show tile 704 23 2 3 2 1 2 0 grid23 weights23 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b10 := box data23 (A:=grid23) (g:=0) (by decide) (by decide)
    (show tile 704 23 3 4 2 0 2 0 grid23 weights23 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b11 := box data23 (A:=grid23) (g:=0) (by decide) (by decide)
    (show tile 704 23 3 4 2 1 2 0 grid23 weights23 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  exact verified (by decide)
    (((b0.join b1).join (b2.split b3)).join (b4.split b5))
    (((b6.join b7).join (b8.split b9)).join (b10.split b11))

end Dipolar.Stencil23
