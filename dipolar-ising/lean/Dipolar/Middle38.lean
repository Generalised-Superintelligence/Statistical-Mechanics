module

public import Dipolar.MiddleTable
public import Dipolar.Middle35

/-!
# Two boundary estimates at crossing 38
-/

@[expose] public section
open Dipolar.EdgeIntervals (Table Verified)
namespace Dipolar.Middle38

set_option maxHeartbeats 200000000
set_option maxRecDepth 30000

def bounds : Table :=
  [(1999150,2024153), (499171,499236), (221413,221416), (124209,124211), (79226,79229), (54797,54800),
   (40073,40076), (30521,30524), (23975,23978), (19296,19299), (15836,15839), (13207,13209),
   (11162,11164), (9540,9543), (8233,8236), (7164,7167), (6278,6281), (5537,5539),
   (4909,4912), (4373,4376), (3912,3915), (3512,3515), (3163,3166), (2856,2859),
   (2585,2587), (2344,2346), (2128,2131), (1934,1937), (1760,1762), (1601,1604),
   (1457,1459), (1325,1327), (1203,1206), (1091,1094), (987,989), (890,893),
   (799,802), (714,717), (649,651), (603,605), (561,563), (523,524),
   (487,488), (454,456), (424,425), (396,397), (369,371), (345,347),
   (323,324), (301,303), (282,283), (263,264), (246,247), (229,231),
   (214,215), (199,201), (186,187), (173,174), (160,162), (149,150),
   (137,139), (127,128), (116,118), (106,108), (97,98), (88,89),
   (79,80), (70,71), (62,63), (54,55), (46,47), (38,39),
   (30,31), (22,23), (15,16), (7,8)]

theorem data : Verified 38 bounds 0 :=
  MiddleTable.verified (by decide) (by decide +kernel)

theorem face : MiddleFaces.face 1152 38 bounds = true := by decide +kernel

theorem tip : MiddleFaces.tip 1408 38 bounds = true := by decide +kernel

end Dipolar.Middle38
