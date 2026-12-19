module

public import Dipolar.StencilCover
public import Dipolar.FiniteWeights

/-!
# A mixed-difference certificate for the crossing of widths 3 and 4
-/

@[expose] public section
open Dipolar.Stencil (weights)
open Dipolar.StencilChart (tile)
open Dipolar.StencilCover (verified box)
open Dipolar.MixedBudget (Pays)
open Dipolar.FiniteWeights
namespace Dipolar.Stencil3

set_option maxHeartbeats 600000000
set_option maxRecDepth 60000

def grid3 : Stencil.Data :=
  ⟨2,
    [[0, 45390],
     [45390, 6984]],
    [45390, 59358], 720216⟩

theorem spectral : Pays 3 (weights grid3) := by
  have b0 := box data3 (A:=grid3) (g:=4787) (by decide) (by decide)
    (show tile 192 3 0 1 20 0 1 4787 grid3 weights3 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b1 := box data3 (A:=grid3) (g:=4787) (by decide) (by decide)
    (show tile 192 3 1 2 20 0 1 4787 grid3 weights3 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b2 := box data3 (A:=grid3) (g:=4787) (by decide) (by decide)
    (show tile 192 3 2 3 20 0 1 4787 grid3 weights3 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b3 := box data3 (A:=grid3) (g:=4787) (by decide) (by decide)
    (show tile 192 3 3 5 20 0 1 4787 grid3 weights3 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b4 := box data3 (A:=grid3) (g:=0) (by decide) (by decide)
    (show tile 160 3 1 2 4 0 1 0 grid3 weights3 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b5 := box data3 (A:=grid3) (g:=0) (by decide) (by decide)
    (show tile 160 3 2 3 4 0 1 0 grid3 weights3 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b6 := box data3 (A:=grid3) (g:=0) (by decide) (by decide)
    (show tile 160 3 3 4 4 0 1 0 grid3 weights3 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b7 := box data3 (A:=grid3) (g:=0) (by decide) (by decide)
    (show tile 160 3 4 5 4 0 1 0 grid3 weights3 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b8 := box data3 (A:=grid3) (g:=0) (by decide) (by decide)
    (show tile 160 3 5 6 4 0 1 0 grid3 weights3 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b9 := box data3 (A:=grid3) (g:=0) (by decide) (by decide)
    (show tile 160 3 3 4 2 0 1 0 grid3 weights3 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b10 := box data3 (A:=grid3) (g:=0) (by decide) (by decide)
    (show tile 160 3 0 1 1 0 1 0 grid3 weights3 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b11 := box data3 (A:=grid3) (g:=0) (by decide) (by decide)
    (show tile 160 3 1 2 1 0 1 0 grid3 weights3 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  exact verified (by decide)
    (((((((((b0.join b1).join b2).join b3).join b4).join b5).join b6).join b7).join b8).join b9)
    (b10.join b11)

end Dipolar.Stencil3
