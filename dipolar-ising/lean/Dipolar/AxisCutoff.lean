module

public import Dipolar.RectangleGap

/-!
# Placing the first flip below the six-corner threshold

The exchange cancels on adding the length-one correction to the
checkerboard background field. Only the vertical alternating series
and the already bounded second transverse coefficient remain.
-/

@[expose] public section
noncomputable section
open Real Finset Dipolar.PlaneKernel Dipolar.PlaneEnergy Dipolar.OpenHamiltonian
open Dipolar.StrongPlaquette Dipolar.RectangleSplit
open Dipolar.SpectralGap (sign sign_norm)
open Dipolar.IntervalPairs (loss)
namespace Dipolar.AxisCutoff

def axial (j : ℤ) := coupling c₁ (0,j) * sign j

theorem point (i j : ℤ) :
    coupling c₁ (i,j) * neel (i,j) + straight 1 (i,j) = if i = 0 then axial j else 0 := by
  by_cases h : i = 0
  · simp [h,straight,neel,IntervalPairs.zero,SpectralGap.sign_zero,axial]
  have l : 1 ≤ i.natAbs := Int.natAbs_pos.mpr h
  simp only [ite_eq_right h,straight,neel,IntervalPairs.formula,min_eq_left l,Nat.cast_one]
  ring

theorem column :
    (∑' j, axial j) = 2 * bulk neel c₁ + side 1 / 2 := by
  have s := RectangleSplit.base.add (RectangleSplit.summable 1)
  have h := RectangleSplit.base.tsum_add (RectangleSplit.summable 1)
  rw [s.tsum_prod] at h
  simp_rw [point] at h
  rw [tsum_eq_single 0 (fun i w => by simp [w])] at h
  simp only [ite_true] at h
  rw [RectangleSplit.field] at h
  rw [side]
  linarith only [h]

theorem summable : Summable axial := by
  have v : Function.Injective (fun i : ℤ => ((0,i):Site)) := by
    intro i j e
    exact congrArg Prod.snd e
  have u := RectangleSplit.base.comp_injective v
  exact u.congr fun j => by simp only [Function.comp_apply,neel,SpectralGap.sign_zero,one_mul,axial]

theorem even (j : ℤ) : axial (-j) = axial j := by
  simp [axial,OpenHamiltonian.formula,radiusSq,SpectralGap.sign_neg]

theorem half : (∑' j, axial j) = 2 * ∑' n : ℕ, axial n := by
  have a : Summable (fun n : ℕ => axial n) := summable.comp_injective Nat.cast_injective
  have b : Summable (fun n : ℕ => axial (-(n:ℤ))) :=
    summable.comp_injective (neg_injective.comp Nat.cast_injective)
  have z : axial 0 = 0 := by
    change coupling c₁ 0 * sign 0 = 0
    rw [OpenHamiltonian.origin,zero_mul]
  have h := Summable.tsum_of_nat_of_neg (f := axial) a b
  simp_rw [even,z,sub_zero] at h
  rw [h,two_mul]

theorem natural (n : ℕ) : axial n =
    (1/(n:ℝ)^3 - if n = 1 then c₁ else 0) * (-1:ℝ)^n := by
  have e : (n:ℝ)^2 = 1 ↔ n = 1 := by
    constructor
    · intro h
      have g : (n:ℝ) = 1 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
      exact_mod_cast g
    · rintro rfl
      norm_num
  have r : ((n:ℝ)^2) ^ (-(3/2:ℝ)) = 1/(n:ℝ)^3 := by
    by_cases h : n = 0
    · norm_num [h,Real.zero_rpow (by norm_num : -(3/2:ℝ) ≠ 0)]
    rw [GaussianMoment.value (by positivity),sqrt_sq (Nat.cast_nonneg _)]
    field_simp
  simp only [axial,OpenHamiltonian.formula,radiusSq,Int.cast_zero,Int.cast_natCast,
    zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,e,r,sign,Periodization.mode,ite_true,zpow_natCast]

theorem tail : 0 ≤ ∑' n : ℕ, axial (↑(n+12:ℕ)) := by
  let f := fun n : ℕ => axial (↑(n+12:ℕ))
  have t : Summable (fun n : ℕ => axial n) := summable.comp_injective Nat.cast_injective
  have s : Summable f := (summable_nat_add_iff 12).mpr t
  have e : Summable (fun k : ℕ => f (2*k)) := s.comp_injective (by intro i j h; omega)
  have o : Summable (fun k : ℕ => f (2*k+1)) := s.comp_injective (by
    intro i j h; change 2*i+1 = 2*j+1 at h; omega)
  rw [(HasSum.even_add_odd (f := f) e.hasSum o.hasSum).tsum_eq,← e.tsum_add o]
  apply tsum_nonneg
  intro n
  have z : 1/(2*(n:ℝ)+1+12)^3 ≤ 1/(2*(n:ℝ)+12)^3 := by gcongr; linarith
  simp only [f,natural,ite_eq_right (by omega : 2*n+12 ≠ 1),
    ite_eq_right (by omega : 2*n+1+12 ≠ 1)]
  norm_num [pow_add,pow_mul]
  simpa only [one_div] using z

theorem estimate : c₁ - 902/1000 < ∑' n : ℕ, axial n := by
  have t : Summable (fun n : ℕ => axial n) := summable.comp_injective Nat.cast_injective
  have p : c₁ - 902/1000 < ∑ n ∈ range 12, axial n := by
    norm_num [sum_range_succ,natural]
    linarith
  rw [t.sum_add_tsum_nat_add 12 |>.symm]
  exact lt_add_of_lt_of_nonneg p tail

theorem cutoff : CheckerSelection.cost < 273/200 := by
  have r : √2 ≤ 14143/10000 := GaussianMoment.upper (by norm_num) (by norm_num)
  rw [CheckerSelection.cost,CheckerSelection.single]
  change 4 * (-4 * bulk neel c₁) - 16*(1-c₁) + 2*√2 < 273/200
  linarith only [r,estimate,half,column,SideGap.upper]

end Dipolar.AxisCutoff
