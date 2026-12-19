module

public import Dipolar.Stencil22
public import Dipolar.LateWeights

/-!
# A mixed-difference certificate for the crossing of widths 26 and 27
-/

@[expose] public section
open Dipolar.Stencil (weights)
open Dipolar.StencilChart (tile)
open Dipolar.StencilCover (verified box)
open Dipolar.MixedBudget (Pays)
open Dipolar.LateWeights
namespace Dipolar.Stencil26

set_option maxHeartbeats 600000000
set_option maxRecDepth 60000

def grid26 : Stencil.Data :=
  ⟨5,
    [[699549, 130400, 48546, 48546, 48546],
     [130400, 58022, 28609, 28609, 28609],
     [48546, 28609, 20302, 20302, 20302],
     [48546, 28609, 20302, 20302, 20302],
     [48546, 28609, 20302, 20302, 20302]],
    [617160, 235900, 139755, 139755, 139755], 0⟩

theorem spectral : Pays 26 (weights grid26) := by
  have b0 := box data26 (A:=grid26) (g:=0) (by decide) (by decide)
    (show tile 672 26 0 1 2 0 1 0 grid26 weights26 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b1 := box data26 (A:=grid26) (g:=0) (by decide) (by decide)
    (show tile 672 26 1 2 2 0 1 0 grid26 weights26 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b2 := box data26 (A:=grid26) (g:=0) (by decide) (by decide)
    (show tile 800 26 2 3 2 0 2 0 grid26 weights26 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b3 := box data26 (A:=grid26) (g:=0) (by decide) (by decide)
    (show tile 800 26 2 3 2 1 2 0 grid26 weights26 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b4 := box data26 (A:=grid26) (g:=0) (by decide) (by decide)
    (show tile 800 26 3 4 2 0 2 0 grid26 weights26 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b5 := box data26 (A:=grid26) (g:=0) (by decide) (by decide)
    (show tile 800 26 3 4 2 1 2 0 grid26 weights26 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b6 := box data26 (A:=grid26) (g:=0) (by decide) (by decide)
    (show tile 672 26 0 1 2 0 1 0 grid26 weights26 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b7 := box data26 (A:=grid26) (g:=0) (by decide) (by decide)
    (show tile 672 26 1 2 2 0 1 0 grid26 weights26 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b8 := box data26 (A:=grid26) (g:=0) (by decide) (by decide)
    (show tile 800 26 2 3 2 0 2 0 grid26 weights26 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b9 := box data26 (A:=grid26) (g:=0) (by decide) (by decide)
    (show tile 800 26 2 3 2 1 2 0 grid26 weights26 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b10 := box data26 (A:=grid26) (g:=0) (by decide) (by decide)
    (show tile 800 26 3 4 2 0 2 0 grid26 weights26 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b11 := box data26 (A:=grid26) (g:=0) (by decide) (by decide)
    (show tile 800 26 3 4 2 1 2 0 grid26 weights26 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  exact verified (by decide)
    (((b0.join b1).join (b2.split b3)).join (b4.split b5))
    (((b6.join b7).join (b8.split b9)).join (b10.split b11))

end Dipolar.Stencil26
