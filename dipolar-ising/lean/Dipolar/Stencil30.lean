module

public import Dipolar.Stencil26
public import Dipolar.LateWeights

/-!
# A mixed-difference certificate for the crossing of widths 30 and 31
-/

@[expose] public section
open Dipolar.Stencil (weights)
open Dipolar.StencilChart (tile)
open Dipolar.StencilCover (verified box)
open Dipolar.MixedBudget (Pays)
open Dipolar.LateWeights
namespace Dipolar.Stencil30

set_option maxHeartbeats 600000000
set_option maxRecDepth 60000

def grid30 : Stencil.Data :=
  ⟨5,
    [[703099, 131417, 47463, 47463, 47463],
     [131417, 63010, 28923, 28923, 28923],
     [47463, 28923, 21780, 21780, 21780],
     [47463, 28923, 21780, 21780, 21780],
     [47463, 28923, 21780, 21780, 21780]],
    [614195, 241805, 146667, 146667, 146667], 0⟩

theorem spectral : Pays 30 (weights grid30) := by
  have b0 := box data30 (A:=grid30) (g:=0) (by decide) (by decide)
    (show tile 896 30 0 1 4 0 1 0 grid30 weights30 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b1 := box data30 (A:=grid30) (g:=0) (by decide) (by decide)
    (show tile 896 30 1 2 4 0 1 0 grid30 weights30 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b2 := box data30 (A:=grid30) (g:=0) (by decide) (by decide)
    (show tile 768 30 1 2 2 0 1 0 grid30 weights30 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b3 := box data30 (A:=grid30) (g:=0) (by decide) (by decide)
    (show tile 896 30 2 3 2 0 2 0 grid30 weights30 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b4 := box data30 (A:=grid30) (g:=0) (by decide) (by decide)
    (show tile 896 30 2 3 2 1 2 0 grid30 weights30 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b5 := box data30 (A:=grid30) (g:=0) (by decide) (by decide)
    (show tile 896 30 3 4 2 0 2 0 grid30 weights30 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b6 := box data30 (A:=grid30) (g:=0) (by decide) (by decide)
    (show tile 896 30 3 4 2 1 2 0 grid30 weights30 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b7 := box data30 (A:=grid30) (g:=0) (by decide) (by decide)
    (show tile 768 30 0 1 2 0 1 0 grid30 weights30 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b8 := box data30 (A:=grid30) (g:=0) (by decide) (by decide)
    (show tile 768 30 1 2 2 0 1 0 grid30 weights30 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b9 := box data30 (A:=grid30) (g:=0) (by decide) (by decide)
    (show tile 896 30 2 3 2 0 2 0 grid30 weights30 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b10 := box data30 (A:=grid30) (g:=0) (by decide) (by decide)
    (show tile 896 30 2 3 2 1 2 0 grid30 weights30 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b11 := box data30 (A:=grid30) (g:=0) (by decide) (by decide)
    (show tile 896 30 3 4 2 0 2 0 grid30 weights30 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b12 := box data30 (A:=grid30) (g:=0) (by decide) (by decide)
    (show tile 896 30 3 4 2 1 2 0 grid30 weights30 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
  exact verified (by decide)
    ((((b0.join b1).join b2).join (b3.split b4)).join (b5.split b6))
    (((b7.join b8).join (b9.split b10)).join (b11.split b12))

end Dipolar.Stencil30
