module

public import Dipolar.MiddleTable
public import Dipolar.MiddleFaces

/-!
# Two boundary estimates at crossing 32
-/

@[expose] public section
open Dipolar.EdgeIntervals (Table Verified)
namespace Dipolar.Middle32

set_option maxHeartbeats 200000000
set_option maxRecDepth 30000

def bounds : Table :=
  [(1998813,2023817), (498847,498913), (221101,221104), (123908,123911), (78935,78938), (54515,54519),
   (39799,39802), (30254,30257), (23714,23718), (19041,19044), (15586,15589), (12960,12964),
   (10918,10922), (9300,9303), (7994,7998), (6927,6930), (6042,6045), (5300,5304),
   (4672,4675), (4135,4138), (3672,3675), (3269,3273), (2917,2920), (2606,2610),
   (2330,2334), (2084,2087), (1862,1865), (1661,1664), (1478,1481), (1310,1314),
   (1156,1159), (1013,1016), (905,907), (830,832), (762,764), (701,702),
   (645,647), (594,596), (548,549), (505,507), (466,468), (430,432),
   (397,399), (366,368), (338,339), (311,313), (287,288), (263,265),
   (242,243), (221,223), (202,203), (184,185), (166,168), (150,151),
   (134,135), (119,120), (104,106), (90,91), (77,78), (63,64),
   (50,51), (37,38), (25,26), (12,13)]

theorem data : Verified 32 bounds 0 :=
  MiddleTable.verified (by decide) (by decide +kernel)

theorem face : MiddleFaces.face 960 32 bounds = true := by decide +kernel

theorem tip : MiddleFaces.tip 1216 32 bounds = true := by decide +kernel

end Dipolar.Middle32
