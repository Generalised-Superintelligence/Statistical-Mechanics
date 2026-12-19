module

public import Dipolar.StencilCutoff
public import Dipolar.Stencil17
public import Dipolar.Stencil18
public import Dipolar.Stencil19
public import Dipolar.Stencil20
public import Dipolar.Stencil21
public import Dipolar.Stencil22
public import Dipolar.Stencil23

/-!
# Exclusion of all changes on two or more columns at crossings 17 through 23
-/

@[expose] public section
open Dipolar.ColumnCriterion (Test)
namespace Dipolar.StencilMiddle

set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

theorem test17 : Test 17 :=
  StencilCutoff.ranked (Q:=4) WiderWeights.data17 (A:=Stencil17.grid17) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Stencil17.spectral (by decide +kernel) (by decide +kernel)

theorem test18 : Test 18 :=
  StencilCutoff.ranked (Q:=4) WiderWeights.data18 (A:=Stencil18.grid18) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Stencil18.spectral (by decide +kernel) (by decide +kernel)

theorem test19 : Test 19 :=
  StencilCutoff.ranked (Q:=4) WiderWeights.data19 (A:=Stencil19.grid19) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Stencil19.spectral (by decide +kernel) (by decide +kernel)

theorem test20 : Test 20 :=
  StencilCutoff.ranked (Q:=4) WiderWeights.data20 (A:=Stencil20.grid20) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Stencil20.spectral (by decide +kernel) (by decide +kernel)

theorem test21 : Test 21 :=
  StencilCutoff.ranked (Q:=4) WiderWeights.data21 (A:=Stencil21.grid21) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Stencil21.spectral (by decide +kernel) (by decide +kernel)

theorem test22 : Test 22 :=
  StencilCutoff.ranked (Q:=4) LateWeights.data22 (A:=Stencil22.grid22) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Stencil22.spectral (by decide +kernel) (by decide +kernel)

theorem test23 : Test 23 :=
  StencilCutoff.ranked (Q:=4) LateWeights.data23 (A:=Stencil23.grid23) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Stencil23.spectral (by decide +kernel) (by decide +kernel)

end Dipolar.StencilMiddle
