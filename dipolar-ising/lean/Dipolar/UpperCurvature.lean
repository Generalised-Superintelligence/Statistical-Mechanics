module

public import Dipolar.AngularFloor

/-!
# Quadratic coefficient at the upper edge
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open Dipolar.AngularProduct Dipolar.AngularFloor Dipolar.AngularPrefix
open Dipolar.ExactPowers Dipolar.QuarterIntegral Dipolar.PlaneKernel
namespace Dipolar.UpperCurvature

def poly (q : ℝ) := rightWeight q *
    (q^2 * (4*q^3*(1+q^3)^2)*(4*q^5*(1+q^5)^2) +
     q^6 * (4*q*(1+q)^2)*(4*q^5*(1+q^5)^2) +
     q^10 * (4*q*(1+q)^2)*(4*q^3*(1+q^3)^2))

def powers : List Term :=
  [(10,128), (12,-128), (13,512), (14,-128), (15,-512), (16,-128), (17,-1024), (18,1152),
   (20,-2176), (21,512), (22,-1024), (23,1536), (24,2688), (26,1408), (28,2688), (29,512),
   (30,-2304), (31,512), (32,-2304), (33,512), (34,-1024), (35,-1536), (36,640), (37,-4096),
   (38,-896), (39,-6144), (40,-3712), (41,-3584), (42,-7040), (43,1536), (44,-3584),
   (45,10752), (46,11264), (47,14848), (48,18432), (49,11776), (50,23296), (51,1536),
   (52,3328), (53,-14848), (54,-22144), (55,-22016), (56,-38272), (57,-19456), (58,-36480),
   (59,-7168), (60,-1664), (61,8704), (62,33792), (63,20992), (64,43520), (65,24064),
   (66,27904), (67,13824), (68,640), (69,-3072), (70,-26752), (71,-15360), (72,-31616),
   (73,-17920), (74,-16640), (75,-12800), (76,3456), (77,-1024), (78,14976), (79,8192),
   (80,11904), (81,9728), (82,5760), (83,6656), (84,-2432), (85,1024), (86,-6528), (87,-3072),
   (88,-768), (89,-4096), (90,1280), (91,-2048), (92,-768), (93,1024), (94,-256), (95,1024),
   (96,256), (98,256)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem expand (q : ℝ) : series powers q = poly q := by
  norm_num [series,powers]
  unfold poly rightWeight high core
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem lower : 319/1000 < value powers := by
  have a : 319000000 < certificate powers := by decide +kernel
  have b := bound powers
  have c : (319000000:ℝ) < certificate powers := by exact_mod_cast a
  norm_num [ExactPowers.scale] at b
  linarith only [b,c]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem integrate :
    IntegrableOn (fun t => density t * poly (exp (-t))) (Ioi 0) ∧
    319/1000 < ∫ t in Ioi 0, density t * poly (exp (-t)) := by
  have p : ∀ e ∈ powers, 0 < e.1 := by simp [powers]
  obtain ⟨i,e⟩ := QuarterIntegral.integrate _ p
  simp_rw [expand] at i e
  exact ⟨i,e.symm ▸ lower⟩

end Dipolar.UpperCurvature
