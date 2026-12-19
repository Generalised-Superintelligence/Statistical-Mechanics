module

public import Dipolar.MiddleTable
public import Dipolar.Middle36

/-!
# Two boundary estimates at crossing 39
-/

@[expose] public section
open Dipolar.EdgeIntervals (Table Verified)
namespace Dipolar.Middle39

set_option maxHeartbeats 200000000
set_option maxRecDepth 30000

def bounds : Table :=
  [(1999192,2024195), (499211,499277), (221452,221455), (124246,124249), (79262,79265), (54833,54836),
   (40108,40111), (30555,30557), (24008,24011), (19328,19331), (15868,15871), (13238,13241),
   (11192,11195), (9571,9573), (8263,8266), (7194,7196), (6308,6311), (5566,5569),
   (4938,4941), (4402,4405), (3941,3944), (3542,3544), (3193,3195), (2886,2889),
   (2615,2618), (2374,2377), (2159,2162), (1966,1969), (1792,1795), (1634,1637),
   (1490,1493), (1359,1362), (1239,1241), (1127,1130), (1025,1027), (929,932),
   (840,842), (756,759), (677,680), (617,619), (575,576), (536,537),
   (500,501), (466,468), (436,437), (407,409), (381,382), (356,358),
   (333,335), (312,313), (292,293), (273,275), (256,257), (239,241),
   (224,225), (209,211), (195,197), (182,184), (170,171), (158,160),
   (147,148), (136,138), (126,127), (116,118), (107,108), (98,99),
   (89,91), (81,82), (73,74), (65,66), (57,58), (49,51),
   (42,43), (35,36), (28,29), (20,22), (13,14), (6,7)]

theorem data : Verified 39 bounds 0 :=
  MiddleTable.verified (by decide) (by decide +kernel)

theorem face : MiddleFaces.face 1216 39 bounds = true := by decide +kernel

theorem tip : MiddleFaces.tip 1472 39 bounds = true := by decide +kernel

end Dipolar.Middle39
