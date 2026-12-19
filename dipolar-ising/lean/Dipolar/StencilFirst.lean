module

public import Dipolar.StencilCutoff
public import Dipolar.Stencil6
public import Dipolar.Stencil7
public import Dipolar.Stencil8
public import Dipolar.Stencil9
public import Dipolar.Stencil10
public import Dipolar.Stencil11
public import Dipolar.Stencil12
public import Dipolar.Stencil13
public import Dipolar.Stencil14
public import Dipolar.Stencil15
public import Dipolar.Stencil16

/-!
# Exclusion of all changes on two or more columns at crossings 6 through 16
-/

@[expose] public section
open Dipolar.ColumnCriterion (Test)
namespace Dipolar.StencilFirst

set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

theorem test6 : Test 6 :=
  StencilCutoff.simple FiniteWeights.data6 (A:=Stencil6.grid6) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel)
    Stencil6.spectral (by decide +kernel)

theorem test7 : Test 7 :=
  StencilCutoff.simple FiniteWeights.data7 (A:=Stencil7.grid7) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel)
    Stencil7.spectral (by decide +kernel)

theorem test8 : Test 8 :=
  StencilCutoff.simple FiniteWeights.data8 (A:=Stencil8.grid8) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel)
    Stencil8.spectral (by decide +kernel)

theorem test9 : Test 9 :=
  StencilCutoff.ranked (Q:=3) FiniteWeights.data9 (A:=Stencil9.grid9) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Stencil9.spectral (by decide +kernel) (by decide +kernel)

theorem test10 : Test 10 :=
  StencilCutoff.ranked (Q:=4) WiderWeights.data10 (A:=Stencil10.grid10) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Stencil10.spectral (by decide +kernel) (by decide +kernel)

theorem test11 : Test 11 :=
  StencilCutoff.ranked (Q:=4) WiderWeights.data11 (A:=Stencil11.grid11) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Stencil11.spectral (by decide +kernel) (by decide +kernel)

theorem test12 : Test 12 :=
  StencilCutoff.ranked (Q:=4) WiderWeights.data12 (A:=Stencil12.grid12) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Stencil12.spectral (by decide +kernel) (by decide +kernel)

theorem test13 : Test 13 :=
  StencilCutoff.ranked (Q:=4) WiderWeights.data13 (A:=Stencil13.grid13) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Stencil13.spectral (by decide +kernel) (by decide +kernel)

theorem test14 : Test 14 :=
  StencilCutoff.ranked (Q:=4) WiderWeights.data14 (A:=Stencil14.grid14) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Stencil14.spectral (by decide +kernel) (by decide +kernel)

theorem test15 : Test 15 :=
  StencilCutoff.ranked (Q:=4) WiderWeights.data15 (A:=Stencil15.grid15) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Stencil15.spectral (by decide +kernel) (by decide +kernel)

theorem test16 : Test 16 :=
  StencilCutoff.ranked (Q:=4) WiderWeights.data16 (A:=Stencil16.grid16) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Stencil16.spectral (by decide +kernel) (by decide +kernel)

end Dipolar.StencilFirst
