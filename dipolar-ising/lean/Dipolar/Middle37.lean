module

public import Dipolar.MiddleTable
public import Dipolar.Middle34

/-!
# Two boundary estimates at crossing 37
-/

@[expose] public section
open Dipolar.EdgeIntervals (Table Verified)
namespace Dipolar.Middle37

set_option maxHeartbeats 200000000
set_option maxRecDepth 30000

def bounds : Table :=
  [(1999105,2024108), (499127,499193), (221370,221373), (124168,124171), (79186,79189), (54759,54762),
   (40036,40039), (30485,30487), (23940,23943), (19261,19264), (15802,15805), (13173,13176),
   (11129,11132), (9508,9511), (8201,8204), (7132,7135), (6247,6249), (5505,5508),
   (4877,4880), (4341,4344), (3880,3883), (3480,3483), (3131,3134), (2823,2826),
   (2552,2555), (2310,2313), (2094,2097), (1900,1903), (1724,1727), (1565,1568),
   (1419,1422), (1286,1289), (1163,1166), (1050,1053), (944,947), (846,849),
   (754,756), (684,685), (634,636), (589,590), (547,549), (509,511),
   (474,475), (441,443), (411,413), (384,385), (358,359), (334,335),
   (311,313), (290,292), (271,272), (252,254), (235,236), (219,220),
   (203,205), (189,190), (175,176), (162,163), (150,151), (138,139),
   (127,128), (116,117), (105,107), (95,96), (86,87), (76,77),
   (67,68), (58,59), (49,50), (41,42), (32,33), (24,25),
   (16,17), (8,9)]

theorem data : Verified 37 bounds 0 :=
  MiddleTable.verified (by decide) (by decide +kernel)

theorem face : MiddleFaces.face 1152 37 bounds = true := by decide +kernel

theorem tip : MiddleFaces.tip 1408 37 bounds = true := by decide +kernel

end Dipolar.Middle37
