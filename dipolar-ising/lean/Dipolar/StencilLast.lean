module

public import Dipolar.StencilCutoff
public import Dipolar.Stencil24
public import Dipolar.Stencil25
public import Dipolar.Stencil26
public import Dipolar.Stencil27
public import Dipolar.Stencil28
public import Dipolar.Stencil29
public import Dipolar.Stencil30
public import Dipolar.Stencil31

/-!
# Exclusion of all changes on two or more columns at crossings 24 through 31
-/

@[expose] public section
open Dipolar.ColumnCriterion (Test)
namespace Dipolar.StencilLast

set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

theorem test24 : Test 24 :=
  StencilCutoff.ranked (Q:=5) LateWeights.data24 (A:=Stencil24.grid24) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Stencil24.spectral (by decide +kernel) (by decide +kernel)

theorem test25 : Test 25 :=
  StencilCutoff.ranked (Q:=5) LateWeights.data25 (A:=Stencil25.grid25) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Stencil25.spectral (by decide +kernel) (by decide +kernel)

theorem test26 : Test 26 :=
  StencilCutoff.ranked (Q:=5) LateWeights.data26 (A:=Stencil26.grid26) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Stencil26.spectral (by decide +kernel) (by decide +kernel)

theorem test27 : Test 27 :=
  StencilCutoff.ranked (Q:=5) LateWeights.data27 (A:=Stencil27.grid27) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Stencil27.spectral (by decide +kernel) (by decide +kernel)

theorem test28 : Test 28 :=
  StencilCutoff.ranked (Q:=5) LateWeights.data28 (A:=Stencil28.grid28) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Stencil28.spectral (by decide +kernel) (by decide +kernel)

theorem test29 : Test 29 :=
  StencilCutoff.ranked (Q:=5) LateWeights.data29 (A:=Stencil29.grid29) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Stencil29.spectral (by decide +kernel) (by decide +kernel)

theorem test30 : Test 30 :=
  StencilCutoff.ranked (Q:=5) LateWeights.data30 (A:=Stencil30.grid30) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Stencil30.spectral (by decide +kernel) (by decide +kernel)

theorem test31 : Test 31 :=
  StencilCutoff.ranked (Q:=5) LateWeights.data31 (A:=Stencil31.grid31) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Stencil31.spectral (by decide +kernel) (by decide +kernel)

end Dipolar.StencilLast
