module

public import Dipolar.Stencil10
public import Dipolar.WiderWeights

/-!
# A mixed-difference certificate for the crossing of widths 14 and 15
-/

@[expose] public section
open Dipolar.Stencil (weights)
open Dipolar.StencilChart (tile)
open Dipolar.StencilCover (verified box)
open Dipolar.MixedBudget (Pays)
open Dipolar.WiderWeights
namespace Dipolar.Stencil14

set_option maxHeartbeats 600000000
set_option maxRecDepth 60000

def grid14 : Stencil.Data :=
  ⟨5,
    [[550802, 164391, 21717, 21717, 21717],
     [164391, 164391, 21717, 21717, 21717],
     [21717, 21717, 17727, 17727, 17727],
     [21717, 21717, 17727, 17727, 17727],
     [21717, 21717, 17727, 17727, 17727]],
    [559235, 366030, 130074, 130074, 130074], 0⟩

theorem spectral : Pays 14 (weights grid14) := by
  have b0 := box data14 (A:=grid14) (g:=0) (by decide) (by decide)
    (show tile 480 14 0 1 4 0 1 0 grid14 weights14 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b1 := box data14 (A:=grid14) (g:=0) (by decide) (by decide)
    (show tile 480 14 1 2 4 0 1 0 grid14 weights14 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b2 := box data14 (A:=grid14) (g:=0) (by decide) (by decide)
    (show tile 416 14 1 2 2 0 1 0 grid14 weights14 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b3 := box data14 (A:=grid14) (g:=0) (by decide) (by decide)
    (show tile 480 14 4 5 4 0 1 0 grid14 weights14 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b4 := box data14 (A:=grid14) (g:=0) (by decide) (by decide)
    (show tile 480 14 5 6 4 0 1 0 grid14 weights14 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b5 := box data14 (A:=grid14) (g:=0) (by decide) (by decide)
    (show tile 416 14 3 4 2 0 1 0 grid14 weights14 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b6 := box data14 (A:=grid14) (g:=0) (by decide) (by decide)
    (show tile 352 14 0 1 1 0 1 0 grid14 weights14 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b7 := box data14 (A:=grid14) (g:=0) (by decide) (by decide)
    (show tile 352 14 1 2 1 0 1 0 grid14 weights14 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7
  exact verified (by decide)
    (((((b0.join b1).join b2).join b3).join b4).join b5)
    (b6.join b7)

end Dipolar.Stencil14
