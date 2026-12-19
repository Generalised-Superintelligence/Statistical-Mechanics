module

public import Dipolar.Stencil14
public import Dipolar.WiderWeights

/-!
# A mixed-difference certificate for the crossing of widths 18 and 19
-/

@[expose] public section
open Dipolar.Stencil (weights)
open Dipolar.StencilChart (tile)
open Dipolar.StencilCover (verified box)
open Dipolar.MixedBudget (Pays)
open Dipolar.WiderWeights
namespace Dipolar.Stencil18

set_option maxHeartbeats 600000000
set_option maxRecDepth 60000

def grid18 : Stencil.Data :=
  ⟨5,
    [[698556, 130813, 46107, 46107, 46107],
     [130813, 56032, 27744, 27744, 27744],
     [46107, 27744, 18841, 18841, 18841],
     [46107, 27744, 18841, 18841, 18841],
     [46107, 27744, 18841, 18841, 18841]],
    [733679, 274030, 154423, 154423, 154423], 0⟩

theorem spectral : Pays 18 (weights grid18) := by
  have b0 := box data18 (A:=grid18) (g:=0) (by decide) (by decide)
    (show tile 512 18 0 1 2 0 1 0 grid18 weights18 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b1 := box data18 (A:=grid18) (g:=0) (by decide) (by decide)
    (show tile 512 18 1 2 2 0 1 0 grid18 weights18 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b2 := box data18 (A:=grid18) (g:=0) (by decide) (by decide)
    (show tile 576 18 2 3 2 0 2 0 grid18 weights18 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b3 := box data18 (A:=grid18) (g:=0) (by decide) (by decide)
    (show tile 576 18 2 3 2 1 2 0 grid18 weights18 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b4 := box data18 (A:=grid18) (g:=0) (by decide) (by decide)
    (show tile 576 18 3 4 2 0 2 0 grid18 weights18 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b5 := box data18 (A:=grid18) (g:=0) (by decide) (by decide)
    (show tile 576 18 3 4 2 1 2 0 grid18 weights18 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b6 := box data18 (A:=grid18) (g:=0) (by decide) (by decide)
    (show tile 512 18 0 1 2 0 1 0 grid18 weights18 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b7 := box data18 (A:=grid18) (g:=0) (by decide) (by decide)
    (show tile 512 18 1 2 2 0 1 0 grid18 weights18 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b8 := box data18 (A:=grid18) (g:=0) (by decide) (by decide)
    (show tile 576 18 2 3 2 0 2 0 grid18 weights18 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b9 := box data18 (A:=grid18) (g:=0) (by decide) (by decide)
    (show tile 576 18 2 3 2 1 2 0 grid18 weights18 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b10 := box data18 (A:=grid18) (g:=0) (by decide) (by decide)
    (show tile 576 18 3 4 2 0 2 0 grid18 weights18 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b11 := box data18 (A:=grid18) (g:=0) (by decide) (by decide)
    (show tile 576 18 3 4 2 1 2 0 grid18 weights18 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  exact verified (by decide)
    (((b0.join b1).join (b2.split b3)).join (b4.split b5))
    (((b6.join b7).join (b8.split b9)).join (b10.split b11))

end Dipolar.Stencil18
