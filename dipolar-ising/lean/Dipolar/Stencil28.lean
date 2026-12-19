module

public import Dipolar.Stencil24
public import Dipolar.LateWeights

/-!
# A mixed-difference certificate for the crossing of widths 28 and 29
-/

@[expose] public section
open Dipolar.Stencil (weights)
open Dipolar.StencilChart (tile)
open Dipolar.StencilCover (verified box)
open Dipolar.MixedBudget (Pays)
open Dipolar.LateWeights
namespace Dipolar.Stencil28

set_option maxHeartbeats 600000000
set_option maxRecDepth 60000

def grid28 : Stencil.Data :=
  ⟨5,
    [[699792, 133208, 48562, 48562, 48562],
     [133208, 58874, 28213, 28213, 28213],
     [48562, 28213, 20893, 20893, 20893],
     [48562, 28213, 20893, 20893, 20893],
     [48562, 28213, 20893, 20893, 20893]],
    [619580, 235804, 142281, 142281, 142281], 0⟩

theorem spectral : Pays 28 (weights grid28) := by
  have b0 := box data28 (A:=grid28) (g:=0) (by decide) (by decide)
    (show tile 736 28 0 1 2 0 1 0 grid28 weights28 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b1 := box data28 (A:=grid28) (g:=0) (by decide) (by decide)
    (show tile 736 28 1 2 2 0 1 0 grid28 weights28 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b2 := box data28 (A:=grid28) (g:=0) (by decide) (by decide)
    (show tile 832 28 2 3 2 0 2 0 grid28 weights28 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b3 := box data28 (A:=grid28) (g:=0) (by decide) (by decide)
    (show tile 832 28 2 3 2 1 2 0 grid28 weights28 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b4 := box data28 (A:=grid28) (g:=0) (by decide) (by decide)
    (show tile 832 28 3 4 2 0 2 0 grid28 weights28 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b5 := box data28 (A:=grid28) (g:=0) (by decide) (by decide)
    (show tile 832 28 3 4 2 1 2 0 grid28 weights28 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b6 := box data28 (A:=grid28) (g:=0) (by decide) (by decide)
    (show tile 736 28 0 1 2 0 1 0 grid28 weights28 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b7 := box data28 (A:=grid28) (g:=0) (by decide) (by decide)
    (show tile 736 28 1 2 2 0 1 0 grid28 weights28 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b8 := box data28 (A:=grid28) (g:=0) (by decide) (by decide)
    (show tile 832 28 2 3 2 0 2 0 grid28 weights28 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b9 := box data28 (A:=grid28) (g:=0) (by decide) (by decide)
    (show tile 832 28 2 3 2 1 2 0 grid28 weights28 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b10 := box data28 (A:=grid28) (g:=0) (by decide) (by decide)
    (show tile 832 28 3 4 2 0 2 0 grid28 weights28 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b11 := box data28 (A:=grid28) (g:=0) (by decide) (by decide)
    (show tile 832 28 3 4 2 1 2 0 grid28 weights28 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  exact verified (by decide)
    (((b0.join b1).join (b2.split b3)).join (b4.split b5))
    (((b6.join b7).join (b8.split b9)).join (b10.split b11))

end Dipolar.Stencil28
