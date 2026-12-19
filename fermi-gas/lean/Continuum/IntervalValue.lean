module

public import Continuum.HalfBoundary
public import Continuum.ChordPoint
public import Continuum.IntervalCalibration
public import Continuum.ChordDensityResolvent
public import Continuum.ChordEntropyContinuity

/-!
# Explicit value of the excess entropy for one interval
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open Continuum.TiltBound (size tilt)
open Continuum.IntervalOscillation (boundary)
open Continuum.ChordProfile (correction)
open Continuum.HalfResponse (J)
open Continuum.ChordEntropy (paperConstant b)
namespace Continuum.IntervalValue

theorem field_cost (v : ℝ) : 1 + |v| + v^2 ≤ 3 * size v ^ 8 := by
  have h := TiltBound.one v
  have u := (TiltBound.field_bound v).trans
    (mul_le_mul_of_nonneg_right (TiltBound.tilt_bound v) (TiltBound.positive v).le)
  have d : v^2 ≤ size v ^ 4 := by
    rw [← sq_abs,show size v ^ 4 = (size v * size v)^2 by ring]
    exact pow_le_pow_left₀ (abs_nonneg _) u _
  rw [← sq] at u
  linarith only [one_le_pow₀ h (n := 8),
    u.trans (pow_le_pow_right₀ h (by decide : 2 ≤ (8:ℕ))),
    d.trans (pow_le_pow_right₀ h (by decide : 4 ≤ (8:ℕ)))]

/-- Pointwise localization followed by the cancellation of the two
oppositely oriented frequency triangles. -/
theorem response : IntervalCalibration.ResponseEstimate := by
  obtain ⟨k,C,h,c,e⟩ := HalfOccupation.estimate
  obtain ⟨l,B,p,d,m⟩ := ChordPoint.estimate
  refine ⟨min k l,C+3*B,lt_min h p,by positivity,?_⟩
  intro r u v
  have a := e r u v
  rw [HalfBoundary.identity (zero_lt_one.trans_le u)] at a
  have j : ‖(boundary v r:ℂ) - ↑(correction v)‖ ≤ B * (1+|v|+v^2) * r^(-l) := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact m v r u
  rw [Complex.real_smul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (boundary v r:ℂ) _).trans ?_
  refine (add_le_add a j).trans ?_
  rw [add_mul,add_mul]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le u (neg_le_neg (min_le_left k l))) c) (by positivity)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (field_cost v) d)
    (Real.rpow_le_rpow_of_exponent_le u (neg_le_neg (min_le_right k l)))
    (Real.rpow_nonneg (zero_le_one.trans u) _) (by positivity)).trans_eq ?_
  ring

/-- The interval limit is the hyperbolic constant in the paper
minus the calibrated variance contribution, for every positive order. -/
theorem explicit {α : ℝ} (p : 0 < α) :
    IntervalExcess.constant α = paperConstant α - b α * (1+Real.eulerMascheroniConstant) := by
  have h : IntervalCalibration.AllTails ChordDensity.density :=
    fun _ t => ChordDensity.some_tails t
  have g := IntervalCalibration.identity h ChordDensity.resolvent response p
  rw [Complex.real_smul,ChordEntropy.difference p] at g
  exact Complex.ofReal_injective g

#print axioms response
#print axioms explicit

end Continuum.IntervalValue
