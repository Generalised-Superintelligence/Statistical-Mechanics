module

public import Dipolar.Stencil12
public import Dipolar.WiderWeights

/-!
# A mixed-difference certificate for the crossing of widths 16 and 17
-/

@[expose] public section
open Dipolar.Stencil (weights)
open Dipolar.StencilChart (tile)
open Dipolar.StencilCover (verified box)
open Dipolar.MixedBudget (Pays)
open Dipolar.WiderWeights
namespace Dipolar.Stencil16

set_option maxHeartbeats 600000000
set_option maxRecDepth 60000

def grid16 : Stencil.Data :=
  ⟨5,
    [[706801, 128017, 43360, 43360, 43360],
     [128017, 49471, 28428, 28428, 28428],
     [43360, 28428, 17925, 17925, 17925],
     [43360, 28428, 17925, 17925, 17925],
     [43360, 28428, 17925, 17925, 17925]],
    [719897, 269833, 148695, 148695, 148695], 0⟩

theorem spectral : Pays 16 (weights grid16) := by
  have b0 := box data16 (A:=grid16) (g:=0) (by decide) (by decide)
    (show tile 448 16 0 1 2 0 1 0 grid16 weights16 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b1 := box data16 (A:=grid16) (g:=0) (by decide) (by decide)
    (show tile 448 16 1 2 2 0 1 0 grid16 weights16 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b2 := box data16 (A:=grid16) (g:=0) (by decide) (by decide)
    (show tile 512 16 2 3 2 0 2 0 grid16 weights16 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b3 := box data16 (A:=grid16) (g:=0) (by decide) (by decide)
    (show tile 512 16 2 3 2 1 2 0 grid16 weights16 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b4 := box data16 (A:=grid16) (g:=0) (by decide) (by decide)
    (show tile 512 16 3 4 2 0 2 0 grid16 weights16 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b5 := box data16 (A:=grid16) (g:=0) (by decide) (by decide)
    (show tile 512 16 3 4 2 1 2 0 grid16 weights16 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b6 := box data16 (A:=grid16) (g:=0) (by decide) (by decide)
    (show tile 448 16 0 1 2 0 1 0 grid16 weights16 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b7 := box data16 (A:=grid16) (g:=0) (by decide) (by decide)
    (show tile 448 16 1 2 2 0 1 0 grid16 weights16 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b8 := box data16 (A:=grid16) (g:=0) (by decide) (by decide)
    (show tile 512 16 2 3 2 0 2 0 grid16 weights16 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b9 := box data16 (A:=grid16) (g:=0) (by decide) (by decide)
    (show tile 512 16 2 3 2 1 2 0 grid16 weights16 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b10 := box data16 (A:=grid16) (g:=0) (by decide) (by decide)
    (show tile 512 16 3 4 2 0 2 0 grid16 weights16 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b11 := box data16 (A:=grid16) (g:=0) (by decide) (by decide)
    (show tile 512 16 3 4 2 1 2 0 grid16 weights16 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  exact verified (by decide)
    (((b0.join b1).join (b2.split b3)).join (b4.split b5))
    (((b6.join b7).join (b8.split b9)).join (b10.split b11))

end Dipolar.Stencil16
