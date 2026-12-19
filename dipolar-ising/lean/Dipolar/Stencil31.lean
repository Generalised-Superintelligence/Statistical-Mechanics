module

public import Dipolar.Stencil27
public import Dipolar.LateWeights

/-!
# A mixed-difference certificate for the crossing of widths 31 and 32
-/

@[expose] public section
open Dipolar.Stencil (weights)
open Dipolar.StencilChart (tile)
open Dipolar.StencilCover (verified box)
open Dipolar.MixedBudget (Pays)
open Dipolar.LateWeights
namespace Dipolar.Stencil31

set_option maxHeartbeats 600000000
set_option maxRecDepth 60000

def grid31 : Stencil.Data :=
  ⟨5,
    [[698571, 131007, 49162, 49162, 49162],
     [131007, 62660, 28862, 28862, 28862],
     [49162, 28862, 21716, 21716, 21716],
     [49162, 28862, 21716, 21716, 21716],
     [49162, 28862, 21716, 21716, 21716]],
    [620211, 241068, 146991, 146991, 146991], 0⟩

theorem spectral : Pays 31 (weights grid31) := by
  have b0 := box data31 (A:=grid31) (g:=0) (by decide) (by decide)
    (show tile 928 31 0 1 4 0 1 0 grid31 weights31 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b1 := box data31 (A:=grid31) (g:=0) (by decide) (by decide)
    (show tile 928 31 1 2 4 0 1 0 grid31 weights31 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b2 := box data31 (A:=grid31) (g:=0) (by decide) (by decide)
    (show tile 800 31 1 2 2 0 1 0 grid31 weights31 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b3 := box data31 (A:=grid31) (g:=0) (by decide) (by decide)
    (show tile 928 31 2 3 2 0 2 0 grid31 weights31 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b4 := box data31 (A:=grid31) (g:=0) (by decide) (by decide)
    (show tile 928 31 2 3 2 1 2 0 grid31 weights31 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b5 := box data31 (A:=grid31) (g:=0) (by decide) (by decide)
    (show tile 928 31 3 4 2 0 2 0 grid31 weights31 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b6 := box data31 (A:=grid31) (g:=0) (by decide) (by decide)
    (show tile 928 31 3 4 2 1 2 0 grid31 weights31 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b7 := box data31 (A:=grid31) (g:=0) (by decide) (by decide)
    (show tile 800 31 0 1 2 0 1 0 grid31 weights31 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b8 := box data31 (A:=grid31) (g:=0) (by decide) (by decide)
    (show tile 800 31 1 2 2 0 1 0 grid31 weights31 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b9 := box data31 (A:=grid31) (g:=0) (by decide) (by decide)
    (show tile 928 31 2 3 2 0 2 0 grid31 weights31 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b10 := box data31 (A:=grid31) (g:=0) (by decide) (by decide)
    (show tile 928 31 2 3 2 1 2 0 grid31 weights31 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b11 := box data31 (A:=grid31) (g:=0) (by decide) (by decide)
    (show tile 928 31 3 4 2 0 2 0 grid31 weights31 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b12 := box data31 (A:=grid31) (g:=0) (by decide) (by decide)
    (show tile 928 31 3 4 2 1 2 0 grid31 weights31 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
  exact verified (by decide)
    ((((b0.join b1).join b2).join (b3.split b4)).join (b5.split b6))
    (((b7.join b8).join (b9.split b10)).join (b11.split b12))

end Dipolar.Stencil31
