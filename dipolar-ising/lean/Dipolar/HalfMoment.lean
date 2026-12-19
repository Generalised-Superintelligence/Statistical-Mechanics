module

public import Dipolar.TailSplit
public import Dipolar.GibbsEnergy

/-!
# The half moment of the active interaction

The first moment can diverge. The square root of the distance is
summable throughout the range of exponents. The filtered mass terms retain that bound. The period-step terms have
a finite first moment even after all path multiplicities are counted.
-/

@[expose] public section
noncomputable section
open Real Dipolar.PlaneKernel Dipolar.LatticeDecay Dipolar.FiniteFilter
open Dipolar.MaskDecay Dipolar.GibbsEnergy
open Thermal.Grid (rad physical)
open Thermal.SquareSignal (Plane)
namespace Dipolar.HalfMoment

variable (P : Exponent)

def weight (a : Site) := √(scale a)

theorem nonneg (a : Site) : 0 ≤ weight a := sqrt_nonneg _

theorem le (a : Site) : weight a ≤ scale a := by
  rw [weight,Real.sqrt_le_iff]
  exact ⟨(positive a).le,le_self_pow₀ (one a) (by decide)⟩

theorem compare {i : Plane} (h : i ≠ 0) : weight (point i) ≤ 2 * √(rad i) := by
  have p := Thermal.Grid.rad_nn i
  have r := long ((map_ne_zero_iff point point.injective).mpr h)
  have e : radiusSq (point i) = rad i ^ 2 := (Thermal.SquareSignal.rad_sq i).symm
  rw [e] at r
  rw [weight,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt p]
  have s : scale (point i) ≤ 3 * rad i := by
    nlinarith only [r,p,positive (point i)]
  linarith

theorem raw : Summable (fun a => weight a * |P.interaction a|) := by
  apply point.toEquiv.summable_iff.mp
  have h := Thermal.Grid.physical_sum 2 0 (q := P.s-3/2) (by norm_num; linarith [P.gt])
  refine (h.mul_left 2).of_norm_bounded fun i => ?_
  change ‖weight (point i) * |P.interaction (point i)|‖ ≤ _
  have e := P.radial i
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (nonneg _) (abs_nonneg _))]
  by_cases z : i = 0
  · have b : P.interaction (point i) = 0 := by rw [z,map_zero]; exact P.origin
    rw [b,abs_zero,mul_zero]; positivity
  have r : 0 < rad i := zero_lt_one.trans_le (Thermal.Grid.rad_ge z)
  rw [e,physical,ite_self,sub_zero,abs_of_pos (Real.rpow_pos_of_pos r _),
    abs_of_pos (Real.rpow_pos_of_pos r _)]
  apply (mul_le_mul_of_nonneg_right (compare z) (Real.rpow_pos_of_pos r _).le).trans
  rw [mul_assoc,Real.sqrt_eq_rpow,← Real.rpow_add r]
  exact le_of_eq (by congr 2; ring)

theorem shift (z : Site) : Summable (fun a => weight a * P.interaction (a+z)) := by
  have u : Summable (fun a => weight a * (P.interaction (a+z) - P.interaction a)) := by
    refine (PowerDecay.increment P z).of_norm_bounded ?_
    intro a
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (nonneg _),pow_one]
    exact mul_le_mul_of_nonneg_right (le _) (abs_nonneg _)
  have r : Summable (fun a => weight a * P.interaction a) := by
    simpa only [abs_of_nonneg (P.nonnegative _)] using raw P
  simpa only [mul_sub,sub_add_cancel] using u.add r

theorem main (S : Finset Site) : Summable (fun a => weight a * |P.effective S a|) := by
  have h := (series_sum (w := weight) (g := fun a z => P.interaction (a+z)) (shift P) S 5 0).abs
  simpa only [abs_mul,abs_of_nonneg (nonneg _),shift_series,add_zero,Exponent.effective] using h

theorem total {S : Finset Site} (u : S.Nonempty) :
    Summable fun a => weight a * TailSplit.budget P S a := by
  have v : Summable fun a => weight a * (scale a ^ 2 * |P.rest S a| * 4) := by
    refine ((PowerMask.cubic P u).mul_right 4).of_nonneg_of_le
      (fun a => mul_nonneg (nonneg a) (by positivity)) ?_
    intro a
    exact (mul_le_mul_of_nonneg_right (le a) (by positivity)).trans (le_of_eq (by ring))
  simp only [TailSplit.budget,mul_add]
  exact (main P S).add v

end Dipolar.HalfMoment
