module

public import Dipolar.AngularFloor

/-!
# Constant coefficient at the upper edge
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open Dipolar.AngularProduct Dipolar.AngularFloor Dipolar.AngularPrefix
open Dipolar.ExactPowers Dipolar.QuarterIntegral Dipolar.PlaneKernel
namespace Dipolar.UpperIntercept

def poly (q : ℝ) := rightWeight q *
    (q^2 * (1-(q^3)^2)^2 * (1-(q^5)^2)^2 +
     q^6 * (1-q^2)^2 * (1-(q^5)^2)^2 +
     q^10 * (1-q^2)^2 * (1-(q^3)^2)^2)

def powers : List Term :=
  [(2,8), (4,-16), (8,-32), (10,80), (14,-8), (16,-32), (18,16), (20,-96), (22,-88),
   (24,192), (26,-48), (28,128), (30,-184), (32,160), (34,208), (36,272), (38,-112),
   (40,-736), (42,-920), (44,-672), (46,888), (48,1632), (50,2072), (52,416), (54,-1432),
   (56,-2848), (58,-2656), (60,-144), (62,2352), (64,3200), (66,1880), (68,-64), (70,-2208),
   (72,-2560), (74,-1240), (76,576), (78,1504), (80,1280), (82,552), (84,-416), (86,-864),
   (88,-416), (90,32), (92,112), (94,184), (96,160), (100,-96), (102,-32), (106,16)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem expand (q : ℝ) : series powers q = poly q := by
  norm_num [series,powers]
  unfold poly rightWeight high core
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem lower : 114/100 < value powers := by
  have a : 1140000000 < certificate powers := by decide +kernel
  have b := bound powers
  have c : (1140000000:ℝ) < certificate powers := by exact_mod_cast a
  norm_num [ExactPowers.scale] at b
  linarith only [b,c]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem integrate :
    IntegrableOn (fun t => density t * poly (exp (-t))) (Ioi 0) ∧
    114/100 < ∫ t in Ioi 0, density t * poly (exp (-t)) := by
  have p : ∀ e ∈ powers, 0 < e.1 := by simp [powers]
  obtain ⟨i,e⟩ := QuarterIntegral.integrate _ p
  simp_rw [expand] at i e
  exact ⟨i,e.symm ▸ lower⟩

end Dipolar.UpperIntercept
