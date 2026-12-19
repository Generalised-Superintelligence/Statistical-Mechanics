module

public import Dipolar.MiddleTable
public import Dipolar.Middle33

/-!
# Two boundary estimates at crossing 36
-/

@[expose] public section
open Dipolar.EdgeIntervals (Table Verified)
namespace Dipolar.Middle36

set_option maxHeartbeats 200000000
set_option maxRecDepth 30000

def bounds : Table :=
  [(1999056,2024059), (499080,499146), (221325,221328), (124124,124127), (79144,79147), (54718,54721),
   (39996,39999), (30445,30448), (23902,23905), (19224,19227), (15766,15768), (13137,13140),
   (11093,11096), (9472,9475), (8166,8169), (7097,7100), (6212,6215), (5471,5474),
   (4843,4846), (4307,4310), (3846,3849), (3445,3448), (3096,3098), (2788,2791),
   (2516,2519), (2273,2276), (2057,2060), (1862,1864), (1685,1688), (1525,1528),
   (1378,1381), (1244,1247), (1119,1122), (1004,1007), (897,900), (797,800),
   (721,722), (667,669), (618,620), (574,575), (533,534), (495,496),
   (460,462), (428,429), (398,400), (371,372), (345,347), (321,323),
   (299,301), (278,280), (259,260), (241,242), (223,225), (207,209),
   (192,193), (178,179), (164,165), (151,152), (138,139), (126,127),
   (115,116), (104,105), (93,94), (83,84), (73,74), (63,64),
   (54,55), (44,45), (35,36), (26,27), (17,18), (8,9)]

theorem data : Verified 36 bounds 0 :=
  MiddleTable.verified (by decide) (by decide +kernel)

theorem face : MiddleFaces.face 1088 36 bounds = true := by decide +kernel

theorem tip : MiddleFaces.tip 1344 36 bounds = true := by decide +kernel

end Dipolar.Middle36
