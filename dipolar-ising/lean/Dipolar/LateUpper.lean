module

public import Dipolar.LateWeights
public import Dipolar.StrongNode
public import Dipolar.LateLower

/-!
# Direct node tests for widths 28 through 31
-/

@[expose] public section
open Dipolar.FieldTests Dipolar.LateWeights Dipolar.CornerReduction

namespace Dipolar.LateUpper

set_option maxHeartbeats 240000000
set_option maxRecDepth 30000

theorem margin28 : Strong 28 :=
  StrongNode.verified (i:=1598) (j:=977) (by decide) (by decide) data28
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem width28 : Test 28 := margin28.test (by decide)

theorem margin29 : Strong 29 :=
  StrongNode.verified (i:=1651) (j:=1009) (by decide) (by decide) data29
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem width29 : Test 29 := margin29.test (by decide)

theorem margin30 : Strong 30 :=
  StrongNode.verified (i:=1704) (j:=1041) (by decide) (by decide) data30
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem width30 : Test 30 := margin30.test (by decide)

theorem margin31 : Strong 31 :=
  StrongNode.verified (i:=1757) (j:=1074) (by decide) (by decide) data31
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem width31 : Test 31 := margin31.test (by decide)

end Dipolar.LateUpper
