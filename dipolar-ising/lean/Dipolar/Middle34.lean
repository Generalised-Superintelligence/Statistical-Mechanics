module

public import Dipolar.MiddleTable
public import Dipolar.MiddleFaces

/-!
# Two boundary estimates at crossing 34
-/

@[expose] public section
open Dipolar.EdgeIntervals (Table Verified)
namespace Dipolar.Middle34

set_option maxHeartbeats 200000000
set_option maxRecDepth 30000

def bounds : Table :=
  [(1998945,2023948), (498973,499039), (221222,221226), (124025,124028), (79048,79051), (54625,54628),
   (39905,39909), (30357,30361), (23816,23819), (19140,19143), (15683,15686), (13056,13059),
   (11013,11016), (9393,9396), (8087,8091), (7019,7022), (6134,6138), (5393,5396),
   (4765,4768), (4229,4232), (3767,3770), (3366,3369), (3015,3018), (2706,2709),
   (2432,2436), (2188,2192), (1970,1973), (1772,1775), (1593,1596), (1430,1433),
   (1280,1284), (1142,1146), (1014,1018), (895,898), (805,807), (742,744),
   (685,686), (632,634), (585,586), (541,543), (501,503), (464,466),
   (430,432), (399,401), (370,371), (343,344), (318,319), (294,296),
   (273,274), (252,253), (233,234), (215,216), (198,199), (181,183),
   (166,167), (151,153), (137,139), (124,125), (111,112), (99,100),
   (87,88), (75,76), (64,65), (53,54), (42,43), (31,32),
   (20,21), (10,11)]

theorem data : Verified 34 bounds 0 :=
  MiddleTable.verified (by decide) (by decide +kernel)

theorem face : MiddleFaces.face 1024 34 bounds = true := by decide +kernel

theorem tip : MiddleFaces.tip 1280 34 bounds = true := by decide +kernel

end Dipolar.Middle34
