module

public import Dipolar.LateWeights
public import Dipolar.StrongNode
public import Dipolar.WiderBands

/-!
# Direct node tests for widths 22 through 27
-/

@[expose] public section
open Dipolar.FieldTests Dipolar.LateWeights Dipolar.CornerReduction

namespace Dipolar.LateLower

set_option maxHeartbeats 240000000
set_option maxRecDepth 30000

theorem margin22 : Strong 22 :=
  StrongNode.verified (i:=1280) (j:=783) (by decide) (by decide) data22
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem width22 : Test 22 := margin22.test (by decide)

theorem margin23 : Strong 23 :=
  StrongNode.verified (i:=1333) (j:=815) (by decide) (by decide) data23
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem width23 : Test 23 := margin23.test (by decide)

theorem margin24 : Strong 24 :=
  StrongNode.verified (i:=1386) (j:=848) (by decide) (by decide) data24
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem width24 : Test 24 := margin24.test (by decide)

theorem margin25 : Strong 25 :=
  StrongNode.verified (i:=1439) (j:=880) (by decide) (by decide) data25
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem width25 : Test 25 := margin25.test (by decide)

theorem margin26 : Strong 26 :=
  StrongNode.verified (i:=1492) (j:=912) (by decide) (by decide) data26
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem width26 : Test 26 := margin26.test (by decide)

theorem margin27 : Strong 27 :=
  StrongNode.verified (i:=1545) (j:=945) (by decide) (by decide) data27
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem width27 : Test 27 := margin27.test (by decide)

end Dipolar.LateLower
