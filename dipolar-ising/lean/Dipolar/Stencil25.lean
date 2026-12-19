module

public import Dipolar.Stencil21
public import Dipolar.LateWeights

/-!
# A mixed-difference certificate for the crossing of widths 25 and 26
-/

@[expose] public section
open Dipolar.Stencil (weights)
open Dipolar.StencilChart (tile)
open Dipolar.StencilCover (verified box)
open Dipolar.MixedBudget (Pays)
open Dipolar.LateWeights
namespace Dipolar.Stencil25

set_option maxHeartbeats 600000000
set_option maxRecDepth 60000

def grid25 : Stencil.Data :=
  ⟨5,
    [[694921, 132048, 49166, 49166, 49166],
     [132048, 60315, 27126, 27126, 27126],
     [49166, 27126, 20484, 20484, 20484],
     [49166, 27126, 20484, 20484, 20484],
     [49166, 27126, 20484, 20484, 20484]],
    [619603, 231276, 139690, 139690, 139690], 0⟩

theorem spectral : Pays 25 (weights grid25) := by
  have b0 := box data25 (A:=grid25) (g:=0) (by decide) (by decide)
    (show tile 672 25 0 1 2 0 1 0 grid25 weights25 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b1 := box data25 (A:=grid25) (g:=0) (by decide) (by decide)
    (show tile 672 25 1 2 2 0 1 0 grid25 weights25 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b2 := box data25 (A:=grid25) (g:=0) (by decide) (by decide)
    (show tile 768 25 2 3 2 0 2 0 grid25 weights25 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b3 := box data25 (A:=grid25) (g:=0) (by decide) (by decide)
    (show tile 768 25 2 3 2 1 2 0 grid25 weights25 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b4 := box data25 (A:=grid25) (g:=0) (by decide) (by decide)
    (show tile 768 25 3 4 2 0 2 0 grid25 weights25 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b5 := box data25 (A:=grid25) (g:=0) (by decide) (by decide)
    (show tile 768 25 3 4 2 1 2 0 grid25 weights25 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b6 := box data25 (A:=grid25) (g:=0) (by decide) (by decide)
    (show tile 672 25 0 1 2 0 1 0 grid25 weights25 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b7 := box data25 (A:=grid25) (g:=0) (by decide) (by decide)
    (show tile 672 25 1 2 2 0 1 0 grid25 weights25 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b8 := box data25 (A:=grid25) (g:=0) (by decide) (by decide)
    (show tile 768 25 2 3 2 0 2 0 grid25 weights25 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b9 := box data25 (A:=grid25) (g:=0) (by decide) (by decide)
    (show tile 768 25 2 3 2 1 2 0 grid25 weights25 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b10 := box data25 (A:=grid25) (g:=0) (by decide) (by decide)
    (show tile 768 25 3 4 2 0 2 0 grid25 weights25 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b11 := box data25 (A:=grid25) (g:=0) (by decide) (by decide)
    (show tile 768 25 3 4 2 1 2 0 grid25 weights25 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  exact verified (by decide)
    (((b0.join b1).join (b2.split b3)).join (b4.split b5))
    (((b6.join b7).join (b8.split b9)).join (b10.split b11))

end Dipolar.Stencil25
