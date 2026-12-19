module

public import Dipolar.Stencil5
public import Dipolar.FiniteWeights

/-!
# A mixed-difference certificate for the crossing of widths 9 and 10
-/

@[expose] public section
open Dipolar.Stencil (weights)
open Dipolar.StencilChart (tile)
open Dipolar.StencilCover (verified box)
open Dipolar.MixedBudget (Pays)
open Dipolar.FiniteWeights
namespace Dipolar.Stencil9

set_option maxHeartbeats 600000000
set_option maxRecDepth 60000

def grid9 : Stencil.Data :=
  ⟨4,
    [[544154, 110949, 104261, 104261],
     [110949, 110949, 64069, 13264],
     [104261, 64069, 0, 0],
     [104261, 13264, 0, 0]],
    [927745, 376564, 154932, 87192], 0⟩

theorem spectral : Pays 9 (weights grid9) := by
  have b0 := box data9 (A:=grid9) (g:=0) (by decide) (by decide)
    (show tile 256 9 0 1 1 0 1 0 grid9 weights9 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b1 := box data9 (A:=grid9) (g:=0) (by decide) (by decide)
    (show tile 256 9 1 2 1 0 1 0 grid9 weights9 false true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b2 := box data9 (A:=grid9) (g:=0) (by decide) (by decide)
    (show tile 256 9 0 1 1 0 1 0 grid9 weights9 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have b3 := box data9 (A:=grid9) (g:=0) (by decide) (by decide)
    (show tile 256 9 1 2 1 0 1 0 grid9 weights9 true true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at b0 b1 b2 b3
  exact verified (by decide)
    (b0.join b1)
    (b2.join b3)

end Dipolar.Stencil9
