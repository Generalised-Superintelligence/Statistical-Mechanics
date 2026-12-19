module

public import Dipolar.Stencil25
public import Dipolar.LateWeights

/-!
# A mixed-difference certificate for the crossing of widths 29 and 30
-/

@[expose] public section
open Dipolar.Stencil (weights)
open Dipolar.StencilChart (tile)
open Dipolar.StencilCover (verified box)
open Dipolar.MixedBudget (Pays)
open Dipolar.LateWeights
namespace Dipolar.Stencil29

set_option maxHeartbeats 600000000
set_option maxRecDepth 60000

def grid29 : Stencil.Data :=
  ⟨5,
    [[695935, 119063, 50366, 50366, 50366],
     [119063, 39415, 39415, 39415, 39415],
     [50366, 39415, 23489, 23489, 23489],
     [50366, 39415, 23489, 12279, 12279],
     [50366, 39415, 23489, 12279, 12279]],
    [615381, 268349, 164425, 124069, 124069], 0⟩

theorem spectral : Pays 29 (weights grid29) := by
  have b0 := box data29 (A:=grid29) (g:=0) (by decide) (by decide)
    (show tile 768 29 0 1 2 0 1 0 grid29 weights29 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b1 := box data29 (A:=grid29) (g:=0) (by decide) (by decide)
    (show tile 768 29 1 2 2 0 1 0 grid29 weights29 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b2 := box data29 (A:=grid29) (g:=0) (by decide) (by decide)
    (show tile 864 29 2 3 2 0 2 0 grid29 weights29 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b3 := box data29 (A:=grid29) (g:=0) (by decide) (by decide)
    (show tile 864 29 2 3 2 1 2 0 grid29 weights29 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b4 := box data29 (A:=grid29) (g:=0) (by decide) (by decide)
    (show tile 864 29 3 4 2 0 2 0 grid29 weights29 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b5 := box data29 (A:=grid29) (g:=0) (by decide) (by decide)
    (show tile 864 29 3 4 2 1 2 0 grid29 weights29 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b6 := box data29 (A:=grid29) (g:=0) (by decide) (by decide)
    (show tile 768 29 0 1 2 0 1 0 grid29 weights29 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b7 := box data29 (A:=grid29) (g:=0) (by decide) (by decide)
    (show tile 768 29 1 2 2 0 1 0 grid29 weights29 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b8 := box data29 (A:=grid29) (g:=0) (by decide) (by decide)
    (show tile 864 29 2 3 2 0 2 0 grid29 weights29 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b9 := box data29 (A:=grid29) (g:=0) (by decide) (by decide)
    (show tile 864 29 2 3 2 1 2 0 grid29 weights29 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b10 := box data29 (A:=grid29) (g:=0) (by decide) (by decide)
    (show tile 864 29 3 4 2 0 2 0 grid29 weights29 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b11 := box data29 (A:=grid29) (g:=0) (by decide) (by decide)
    (show tile 864 29 3 4 2 1 2 0 grid29 weights29 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  exact verified (by decide)
    (((b0.join b1).join (b2.split b3)).join (b4.split b5))
    (((b6.join b7).join (b8.split b9)).join (b10.split b11))

end Dipolar.Stencil29
