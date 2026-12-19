module

public import Dipolar.AngularFloor

/-!
# Linear coefficient at the upper edge
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open Dipolar.AngularProduct Dipolar.AngularFloor Dipolar.AngularPrefix
open Dipolar.ExactPowers Dipolar.QuarterIntegral Dipolar.PlaneKernel
namespace Dipolar.UpperSlope

def poly (q : ℝ) := rightWeight q *
    (q^2 * (4*q^3*(1+q^3)^2*(1-(q^5)^2)^2 + (1-(q^3)^2)^2*(4*q^5*(1+q^5)^2)) +
     q^6 * (4*q*(1+q)^2*(1-(q^5)^2)^2 + (1-q^2)^2*(4*q^5*(1+q^5)^2)) +
     q^10 * (4*q*(1+q)^2*(1-(q^3)^2)^2 + (1-q^2)^2*(4*q^3*(1+q^3)^2)))

def powers : List Term :=
  [(5,32), (8,128), (9,-128), (10,-256), (11,32), (13,-128), (15,128), (16,128), (17,480),
   (18,-512), (20,1408), (21,-160), (22,768), (23,-352), (24,-1664), (25,32), (26,-512),
   (27,-96), (28,-1536), (29,-256), (30,1536), (31,-672), (32,512), (33,-672), (34,-512),
   (35,384), (36,-1792), (37,1536), (39,3104), (40,3584), (41,2208), (42,6656), (43,64),
   (44,5248), (45,-3776), (46,-5632), (47,-6176), (48,-12032), (49,-5152), (50,-16896),
   (51,-1216), (52,-4480), (53,4928), (54,11776), (55,8480), (56,23296), (57,7904),
   (58,23040), (59,2688), (60,1536), (61,-3200), (62,-20480), (63,-8160), (64,-26624),
   (65,-9376), (66,-15872), (67,-4736), (68,1280), (69,1760), (70,18432), (71,6432),
   (72,20352), (73,7264), (74,8960), (75,4640), (76,-4992), (77,-320), (78,-11776),
   (79,-4064), (80,-8576), (81,-4416), (82,-3072), (83,-2496), (84,3328), (85,-32), (86,5888),
   (87,1728), (88,1408), (89,2176), (90,-1024), (91,864), (92,-256), (93,-512), (94,-512),
   (95,-512), (96,-512), (97,-320), (99,-128), (100,256), (101,128), (103,64)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem expand (q : ℝ) : series powers q = poly q := by
  norm_num [series,powers]
  unfold poly rightWeight high core
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem lower : 78/100 < value powers := by
  have a : 780000000 < certificate powers := by decide +kernel
  have b := bound powers
  have c : (780000000:ℝ) < certificate powers := by exact_mod_cast a
  norm_num [ExactPowers.scale] at b
  linarith only [b,c]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem integrate :
    IntegrableOn (fun t => density t * poly (exp (-t))) (Ioi 0) ∧
    78/100 < ∫ t in Ioi 0, density t * poly (exp (-t)) := by
  have p : ∀ e ∈ powers, 0 < e.1 := by simp [powers]
  obtain ⟨i,e⟩ := QuarterIntegral.integrate _ p
  simp_rw [expand] at i e
  exact ⟨i,e.symm ▸ lower⟩

end Dipolar.UpperSlope
