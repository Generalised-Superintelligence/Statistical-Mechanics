module

public import Dipolar.WiderWeights
public import Dipolar.StrongNode

/-!
# Closed tests for widths ten through twenty-one

The first bit width is for the near rectangle. The second suffices
for both clipped tests, whose polynomial degree is halved.
-/

@[expose] public section
open Dipolar.FieldTests Dipolar.WiderWeights Dipolar.CornerReduction

namespace Dipolar.WiderChecks

set_option maxHeartbeats 45000000
set_option maxRecDepth 30000

theorem margin10 : Strong 10 :=
  StrongNode.verified (i:=624) (j:=376) (by decide) (by decide) data10
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem width10 : Test 10 := margin10.test (by decide)

theorem margin11 : Strong 11 :=
  StrongNode.verified (i:=673) (j:=406) (by decide) (by decide) data11
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem width11 : Test 11 := margin11.test (by decide)

theorem margin12 : Strong 12 :=
  StrongNode.verified (i:=722) (j:=435) (by decide) (by decide) data12
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem width12 : Test 12 := margin12.test (by decide)

theorem margin13 : Strong 13 :=
  StrongNode.verified (i:=771) (j:=465) (by decide) (by decide) data13
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem width13 : Test 13 := margin13.test (by decide)

theorem margin14 : Strong 14 :=
  StrongNode.verified (i:=820) (j:=494) (by decide) (by decide) data14
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem width14 : Test 14 := margin14.test (by decide)

theorem margin15 : Strong 15 :=
  StrongNode.verified (i:=869) (j:=523) (by decide) (by decide) data15
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem width15 : Test 15 := margin15.test (by decide)

theorem margin16 : Strong 16 :=
  StrongNode.verified (i:=918) (j:=553) (by decide) (by decide) data16
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem width16 : Test 16 := margin16.test (by decide)

theorem margin17 : Strong 17 :=
  StrongNode.verified (i:=967) (j:=582) (by decide) (by decide) data17
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem width17 : Test 17 := margin17.test (by decide)

theorem margin18 : Strong 18 :=
  StrongNode.verified (i:=1016) (j:=612) (by decide) (by decide) data18
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem width18 : Test 18 := margin18.test (by decide)

theorem margin19 : Strong 19 :=
  StrongNode.verified (i:=1065) (j:=641) (by decide) (by decide) data19
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem width19 : Test 19 := margin19.test (by decide)

theorem margin20 : Strong 20 :=
  StrongNode.verified (i:=1114) (j:=670) (by decide) (by decide) data20
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem width20 : Test 20 := margin20.test (by decide)

theorem margin21 : Strong 21 :=
  StrongNode.verified (i:=1163) (j:=700) (by decide) (by decide) data21
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem width21 : Test 21 := margin21.test (by decide)

theorem between {h : ℕ} (l : 10 ≤ h) (r : h ≤ 21) : Test h := by
  interval_cases h
  · exact width10
  · exact width11
  · exact width12
  · exact width13
  · exact width14
  · exact width15
  · exact width16
  · exact width17
  · exact width18
  · exact width19
  · exact width20
  · exact width21

end Dipolar.WiderChecks
