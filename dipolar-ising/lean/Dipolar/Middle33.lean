module

public import Dipolar.MiddleTable
public import Dipolar.MiddleFaces

/-!
# Two boundary estimates at crossing 33
-/

@[expose] public section
open Dipolar.EdgeIntervals (Table Verified)
namespace Dipolar.Middle33

set_option maxHeartbeats 200000000
set_option maxRecDepth 30000

def bounds : Table :=
  [(1998882,2023885), (498913,498979), (221164,221168), (123969,123972), (78994,78997), (54572,54576),
   (39854,39858), (30308,30311), (23767,23770), (19092,19096), (15636,15640), (13010,13013),
   (10968,10971), (9348,9352), (8043,8046), (6975,6978), (6090,6093), (5349,5352),
   (4721,4724), (4184,4187), (3722,3725), (3320,3323), (2968,2972), (2659,2662),
   (2384,2387), (2139,2142), (1919,1922), (1720,1723), (1539,1542), (1374,1377),
   (1222,1225), (1082,1085), (951,954), (853,855), (784,786), (722,724),
   (665,667), (614,615), (567,568), (524,525), (484,486), (448,449),
   (414,416), (383,385), (354,356), (328,329), (303,304), (280,281),
   (258,259), (237,239), (218,219), (200,201), (183,184), (167,168),
   (151,152), (136,137), (122,123), (108,109), (95,96), (82,83),
   (70,71), (58,59), (46,47), (34,35), (22,23), (11,12)]

theorem data : Verified 33 bounds 0 :=
  MiddleTable.verified (by decide) (by decide +kernel)

theorem face : MiddleFaces.face 1024 33 bounds = true := by decide +kernel

theorem tip : MiddleFaces.tip 1280 33 bounds = true := by decide +kernel

end Dipolar.Middle33
