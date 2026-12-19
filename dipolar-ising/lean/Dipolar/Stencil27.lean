module

public import Dipolar.Stencil23
public import Dipolar.LateWeights

/-!
# A mixed-difference certificate for the crossing of widths 27 and 28
-/

@[expose] public section
open Dipolar.Stencil (weights)
open Dipolar.StencilChart (tile)
open Dipolar.StencilCover (verified box)
open Dipolar.MixedBudget (Pays)
open Dipolar.LateWeights
namespace Dipolar.Stencil27

set_option maxHeartbeats 600000000
set_option maxRecDepth 60000

def grid27 : Stencil.Data :=
  ⟨5,
    [[701671, 129625, 48470, 48470, 48470],
     [129625, 63754, 29177, 29177, 29177],
     [48470, 29177, 20214, 20214, 20214],
     [48470, 29177, 20214, 20214, 20214],
     [48470, 29177, 20214, 20214, 20214]],
    [617024, 242902, 139756, 139756, 139756], 0⟩

theorem spectral : Pays 27 (weights grid27) := by
  have b0 := box data27 (A:=grid27) (g:=0) (by decide) (by decide)
    (show tile 704 27 0 1 2 0 1 0 grid27 weights27 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b1 := box data27 (A:=grid27) (g:=0) (by decide) (by decide)
    (show tile 704 27 1 2 2 0 1 0 grid27 weights27 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b2 := box data27 (A:=grid27) (g:=0) (by decide) (by decide)
    (show tile 832 27 2 3 2 0 2 0 grid27 weights27 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b3 := box data27 (A:=grid27) (g:=0) (by decide) (by decide)
    (show tile 832 27 2 3 2 1 2 0 grid27 weights27 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b4 := box data27 (A:=grid27) (g:=0) (by decide) (by decide)
    (show tile 832 27 3 4 2 0 2 0 grid27 weights27 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b5 := box data27 (A:=grid27) (g:=0) (by decide) (by decide)
    (show tile 832 27 3 4 2 1 2 0 grid27 weights27 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b6 := box data27 (A:=grid27) (g:=0) (by decide) (by decide)
    (show tile 704 27 0 1 2 0 1 0 grid27 weights27 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b7 := box data27 (A:=grid27) (g:=0) (by decide) (by decide)
    (show tile 704 27 1 2 2 0 1 0 grid27 weights27 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b8 := box data27 (A:=grid27) (g:=0) (by decide) (by decide)
    (show tile 832 27 2 3 2 0 2 0 grid27 weights27 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b9 := box data27 (A:=grid27) (g:=0) (by decide) (by decide)
    (show tile 832 27 2 3 2 1 2 0 grid27 weights27 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b10 := box data27 (A:=grid27) (g:=0) (by decide) (by decide)
    (show tile 832 27 3 4 2 0 2 0 grid27 weights27 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b11 := box data27 (A:=grid27) (g:=0) (by decide) (by decide)
    (show tile 832 27 3 4 2 1 2 0 grid27 weights27 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  exact verified (by decide)
    (((b0.join b1).join (b2.split b3)).join (b4.split b5))
    (((b6.join b7).join (b8.split b9)).join (b10.split b11))

end Dipolar.Stencil27
