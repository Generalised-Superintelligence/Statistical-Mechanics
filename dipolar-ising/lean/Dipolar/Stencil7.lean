module

public import Dipolar.Stencil3
public import Dipolar.FiniteWeights

/-!
# A mixed-difference certificate for the crossing of widths 7 and 8
-/

@[expose] public section
open Dipolar.Stencil (weights)
open Dipolar.StencilChart (tile)
open Dipolar.StencilCover (verified box)
open Dipolar.MixedBudget (Pays)
open Dipolar.FiniteWeights
namespace Dipolar.Stencil7

set_option maxHeartbeats 600000000
set_option maxRecDepth 60000

def grid7 : Stencil.Data :=
  ⟨4,
    [[578894, 138816, 54547, 103726],
     [138816, 118472, 54547, 14021],
     [54547, 54547, 0, 0],
     [103726, 14021, 0, 0]],
    [1173072, 512896, 163641, 131768], 0⟩

theorem spectral : Pays 7 (weights grid7) := by
  have b0 := box data7 (A:=grid7) (g:=503) (by decide) (by decide)
    (show tile 352 7 0 1 16 0 1 503 grid7 weights7 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b1 := box data7 (A:=grid7) (g:=0) (by decide) (by decide)
    (show tile 352 7 1 4 16 0 1 0 grid7 weights7 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b2 := box data7 (A:=grid7) (g:=0) (by decide) (by decide)
    (show tile 288 7 1 2 4 0 1 0 grid7 weights7 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b3 := box data7 (A:=grid7) (g:=0) (by decide) (by decide)
    (show tile 256 7 1 2 2 0 1 0 grid7 weights7 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b4 := box data7 (A:=grid7) (g:=0) (by decide) (by decide)
    (show tile 288 7 4 5 4 0 1 0 grid7 weights7 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b5 := box data7 (A:=grid7) (g:=0) (by decide) (by decide)
    (show tile 288 7 5 6 4 0 1 0 grid7 weights7 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b6 := box data7 (A:=grid7) (g:=0) (by decide) (by decide)
    (show tile 256 7 3 4 2 0 1 0 grid7 weights7 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b7 := box data7 (A:=grid7) (g:=0) (by decide) (by decide)
    (show tile 224 7 0 1 1 0 1 0 grid7 weights7 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b8 := box data7 (A:=grid7) (g:=0) (by decide) (by decide)
    (show tile 224 7 1 2 1 0 1 0 grid7 weights7 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8
  exact verified (by decide)
    ((((((b0.join b1).join b2).join b3).join b4).join b5).join b6)
    (b7.join b8)

end Dipolar.Stencil7
