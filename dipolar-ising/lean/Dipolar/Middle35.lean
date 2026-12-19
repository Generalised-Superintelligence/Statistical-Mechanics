module

public import Dipolar.MiddleTable
public import Dipolar.Middle32

/-!
# Two boundary estimates at crossing 35
-/

@[expose] public section
open Dipolar.EdgeIntervals (Table Verified)
namespace Dipolar.Middle35

set_option maxHeartbeats 200000000
set_option maxRecDepth 30000

def bounds : Table :=
  [(1999003,2024006), (499029,499095), (221276,221279), (124076,124079), (79098,79101), (54673,54676),
   (39952,39955), (30403,30406), (23860,23863), (19184,19187), (15726,15729), (13098,13101),
   (11055,11058), (9434,9438), (8128,8131), (7060,7063), (6175,6178), (5433,5436),
   (4806,4809), (4270,4273), (3808,3811), (3407,3410), (3057,3060), (2749,2752),
   (2476,2479), (2233,2236), (2015,2018), (1819,1822), (1642,1645), (1480,1483),
   (1332,1335), (1196,1199), (1070,1073), (953,956), (844,847), (761,763),
   (703,705), (650,652), (602,604), (558,559), (517,519), (480,482),
   (446,447), (414,415), (385,386), (357,359), (332,333), (308,310),
   (286,288), (266,267), (246,248), (228,230), (211,212), (195,196),
   (180,181), (165,166), (151,153), (138,139), (125,127), (113,115),
   (102,103), (90,92), (79,81), (69,70), (58,59), (48,49),
   (38,39), (28,29), (19,20), (9,10)]

theorem data : Verified 35 bounds 0 :=
  MiddleTable.verified (by decide) (by decide +kernel)

theorem face : MiddleFaces.face 1088 35 bounds = true := by decide +kernel

theorem tip : MiddleFaces.tip 1344 35 bounds = true := by decide +kernel

end Dipolar.Middle35
