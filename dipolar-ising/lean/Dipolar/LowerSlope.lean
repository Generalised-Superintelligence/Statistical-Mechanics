module

public import Dipolar.AngularFloor

/-!
# Linear coefficient at the lower edge
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open Dipolar.AngularProduct Dipolar.AngularFloor Dipolar.AngularPrefix
open Dipolar.ExactPowers Dipolar.QuarterIntegral Dipolar.PlaneKernel
namespace Dipolar.LowerSlope

def poly (q : ℝ) := leftWeight q * q^2 * (4*q^3*(1-q^3)^2)

def powers : List Term :=
  [(5,32), (7,-64), (8,-64), (9,-32), (11,96), (12,192), (13,224), (14,128), (15,-224),
   (16,-192), (17,-512), (18,-384), (19,32), (21,736), (22,384), (23,576), (24,192),
   (25,-608), (26,-128), (27,-736), (28,-192), (29,-96), (31,544), (32,64), (33,320),
   (35,-160), (37,-128), (39,-64), (41,64)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem expand (q : ℝ) : series powers q = poly q := by
  norm_num [series,powers]
  unfold poly leftWeight core
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem lower : 134/1000 < value powers := by
  have a : 134000000 < certificate powers := by decide +kernel
  have b := bound powers
  have c : (134000000:ℝ) < certificate powers := by exact_mod_cast a
  norm_num [ExactPowers.scale] at b
  linarith only [b,c]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem integrate :
    IntegrableOn (fun t => density t * poly (exp (-t))) (Ioi 0) ∧
    134/1000 < ∫ t in Ioi 0, density t * poly (exp (-t)) := by
  have p : ∀ e ∈ powers, 0 < e.1 := by simp [powers]
  obtain ⟨i,e⟩ := QuarterIntegral.integrate _ p
  simp_rw [expand] at i e
  exact ⟨i,e.symm ▸ lower⟩

end Dipolar.LowerSlope
