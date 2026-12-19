module

public import Dipolar.AngularFloor

/-!
# Constant coefficient at the lower edge
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open Dipolar.AngularProduct Dipolar.AngularFloor Dipolar.AngularPrefix
open Dipolar.ExactPowers Dipolar.QuarterIntegral Dipolar.PlaneKernel
namespace Dipolar.LowerIntercept

def poly (q : ℝ) := leftWeight q * q^2 * (1-q^3)^4

def powers : List Term :=
  [(2,8), (4,-16), (5,-32), (6,-8), (7,32), (8,64), (9,64), (10,40), (11,-32), (12,-160),
   (13,-160), (14,-168), (15,64), (16,160), (17,288), (18,320), (19,32), (20,16), (21,-416),
   (22,-336), (23,-320), (24,-96), (25,352), (26,184), (27,416), (28,80), (29,32), (30,-104),
   (31,-320), (32,-96), (33,-160), (34,104), (35,96), (36,64), (37,64), (38,-24), (39,32),
   (40,-32), (41,-32), (42,-16), (44,16)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem expand (q : ℝ) : series powers q = poly q := by
  norm_num [series,powers]
  unfold poly leftWeight core
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem lower : 834/1000 < value powers := by
  have a : 834000000 < certificate powers := by decide +kernel
  have b := bound powers
  have c : (834000000:ℝ) < certificate powers := by exact_mod_cast a
  norm_num [ExactPowers.scale] at b
  linarith only [b,c]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem integrate :
    IntegrableOn (fun t => density t * poly (exp (-t))) (Ioi 0) ∧
    834/1000 < ∫ t in Ioi 0, density t * poly (exp (-t)) := by
  have p : ∀ e ∈ powers, 0 < e.1 := by simp [powers]
  obtain ⟨i,e⟩ := QuarterIntegral.integrate _ p
  simp_rw [expand] at i e
  exact ⟨i,e.symm ▸ lower⟩

end Dipolar.LowerIntercept
