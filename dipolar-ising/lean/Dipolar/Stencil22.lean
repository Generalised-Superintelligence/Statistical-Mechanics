module

public import Dipolar.Stencil18
public import Dipolar.LateWeights

/-!
# A mixed-difference certificate for the crossing of widths 22 and 23
-/

@[expose] public section
open Dipolar.Stencil (weights)
open Dipolar.StencilChart (tile)
open Dipolar.StencilCover (verified box)
open Dipolar.MixedBudget (Pays)
open Dipolar.LateWeights
namespace Dipolar.Stencil22

set_option maxHeartbeats 600000000
set_option maxRecDepth 60000

def grid22 : Stencil.Data :=
  ⟨5,
    [[674984, 147697, 47053, 47053, 47053],
     [147697, 34645, 32231, 32231, 32231],
     [47053, 32231, 19493, 19493, 19493],
     [47053, 32231, 19493, 19493, 19493],
     [47053, 32231, 19493, 19493, 19493]],
    [743980, 285764, 162969, 162969, 162969], 0⟩

theorem spectral : Pays 22 (weights grid22) := by
  have b0 := box data22 (A:=grid22) (g:=0) (by decide) (by decide)
    (show tile 608 22 0 1 2 0 1 0 grid22 weights22 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b1 := box data22 (A:=grid22) (g:=0) (by decide) (by decide)
    (show tile 608 22 1 2 2 0 1 0 grid22 weights22 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b2 := box data22 (A:=grid22) (g:=0) (by decide) (by decide)
    (show tile 672 22 2 3 2 0 2 0 grid22 weights22 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b3 := box data22 (A:=grid22) (g:=0) (by decide) (by decide)
    (show tile 672 22 2 3 2 1 2 0 grid22 weights22 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b4 := box data22 (A:=grid22) (g:=0) (by decide) (by decide)
    (show tile 672 22 3 4 2 0 2 0 grid22 weights22 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b5 := box data22 (A:=grid22) (g:=0) (by decide) (by decide)
    (show tile 672 22 3 4 2 1 2 0 grid22 weights22 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b6 := box data22 (A:=grid22) (g:=0) (by decide) (by decide)
    (show tile 608 22 0 1 2 0 1 0 grid22 weights22 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b7 := box data22 (A:=grid22) (g:=0) (by decide) (by decide)
    (show tile 608 22 1 2 2 0 1 0 grid22 weights22 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b8 := box data22 (A:=grid22) (g:=0) (by decide) (by decide)
    (show tile 672 22 2 3 2 0 2 0 grid22 weights22 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b9 := box data22 (A:=grid22) (g:=0) (by decide) (by decide)
    (show tile 672 22 2 3 2 1 2 0 grid22 weights22 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b10 := box data22 (A:=grid22) (g:=0) (by decide) (by decide)
    (show tile 672 22 3 4 2 0 2 0 grid22 weights22 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b11 := box data22 (A:=grid22) (g:=0) (by decide) (by decide)
    (show tile 672 22 3 4 2 1 2 0 grid22 weights22 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  exact verified (by decide)
    (((b0.join b1).join (b2.split b3)).join (b4.split b5))
    (((b6.join b7).join (b8.split b9)).join (b10.split b11))

end Dipolar.Stencil22
