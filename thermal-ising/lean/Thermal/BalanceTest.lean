module

public import Thermal.BlockSupport

/-!
# A quadratic cost for violating the spin-flip equations

Test the balance equations at all sites of a finite set at once.
The gain is linear in the sum of the errors. The cost of inserting this
test into the partition function is quadratic, provided one spin changes
the sum by a bounded amount. No mixing or small coupling is required.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Specification Thermal.BlockSupport

namespace Thermal.BalanceTest

variable {I : Type} [DecidableEq I] (P : Pair I) (β : ℝ) (g : I → Config I → ℝ)
  (A : Finset I) (η : Config I) (t : ℝ)

def charge (i : I) (x : Config I) :=
  g i (Specification.flip i x) - exp (2 * β * row P i x) * g i x

def total (x : Config I) := ∑ i ∈ A, charge P β g i x

def tilt (y : Config A) := pinnedScore P A η y + t * total P β g A (patch A η y)

theorem ratio (i : A) (y : Config A) :
    Gibbs.weight β (tilt P β g A η t) (Specification.flip i y) *
      exp (2 * β * row P i (patch A η (Specification.flip i y))) =
    Gibbs.weight β (tilt P β g A η t) y *
      exp (β * t * (total P β g A (Specification.flip i.val (patch A η y)) - total P β g A (patch A η y))) := by
  have e := energy_flip P i.property (Specification.flip i.val (patch A η y))
  rw [Specification.flip_flip] at e
  simp only [Gibbs.weight, tilt, pinnedScore, patch_flip]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← exp_add,← exp_add]
  congr 2
  linear_combination β * e

variable {β t} {G C : ℝ}

theorem estimate (temp : 0 < β) (nonneg : 0 ≤ t)
    (size : ∀ i x, g i x ∈ Set.Icc 0 G)
    (osc : ∀ i x, total P β g A x - total P β g A (Specification.flip i x) ≤ C)
    (i : A) :
    Gibbs.avg β (tilt P β g A η t) (fun y => charge P β g i (patch A η y)) ≤ β * t * max C 0 * G := by
  let w := Gibbs.weight β (tilt P β g A η t)
  let f := fun y => w y * (exp (2 * β * row P i (patch A η y)) * g i (patch A η y))
  have e : ∑ y, f y = ∑ y, f (Specification.flip i y) :=
    (Fintype.sum_bijective (Specification.flip i)
      (show Function.Involutive (Specification.flip i) from Specification.flip_flip i).bijective
      (fun y => f (Specification.flip i y)) f (fun _ => rfl)).symm
  change (∑ y, w y * (g i (Specification.flip i.val (patch A η y)) -
    exp (2 * β * row P i (patch A η y)) * g i (patch A η y))) ≤ _
  simp only [mul_sub,sum_sub_distrib]
  change _ - (∑ y, f y) ≤ _
  rw [e,← sum_sub_distrib,← Gibbs.const β (tilt P β g A η t) (β * t * max C 0 * G)]
  refine sum_le_sum fun y _ => ?_
  let x := patch A η y
  let z := β * t * (total P β g A (Specification.flip i.val x) - total P β g A x)
  have h : 1 - exp z ≤ β * t * max C 0 := by
    have a := (osc i x).trans (le_max_left C (0:ℝ))
    have b := mul_le_mul_of_nonneg_left a (mul_nonneg temp.le nonneg)
    have c := add_one_le_exp z
    unfold z at *
    linarith only [b,c]
  have ww : 0 ≤ w y := div_nonneg (exp_pos _).le (Gibbs.Zpos _ _).le
  have r := ratio P β g A η t i y
  change w y * g i (Specification.flip i.val x) - w (Specification.flip i y) * (_ * _) ≤ w y * _
  rw [← mul_assoc,r,patch_flip]
  change w y * g i (Specification.flip i.val x) - w y * exp z * g i (Specification.flip i.val x) ≤ _
  rw [mul_assoc,← mul_sub,← one_sub_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h (size i _).2 (size i _).1
    (mul_nonneg (mul_nonneg temp.le nonneg) (le_max_right ..))) ww

theorem cost (temp : 0 < β) (nonneg : 0 ≤ t)
    (size : ∀ i x, g i x ∈ Set.Icc 0 G)
    (osc : ∀ i x, total P β g A x - total P β g A (Specification.flip i x) ≤ C) :
    Gibbs.free β (tilt P β g A η t) ≤
      Gibbs.free β (pinnedScore P A η) + A.card * (β * max C 0 * G * t^2) := by
  let k := tilt P β g A η t
  let l := fun y => total P β g A (patch A η y)
  have h : Gibbs.avg β k l ≤ A.card * (β * t * max C 0 * G) := by
    let a := fun (i : A) y => charge P β g i.val (patch A η y)
    have e : l = fun y => ∑ i : A, a i y := by
      ext y
      exact (Finset.sum_attach A (fun i => charge P β g i (patch A η y))).symm
    rw [e,Gibbs.total]
    simpa only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] using
      (sum_le_sum (s := univ) (fun i _ => estimate P g A η temp nonneg size osc i))
  have a := Gibbs.support β k (pinnedScore P A η) temp
  have e : (fun y => pinnedScore P A η y - k y) = fun y => (-t) * l y := by
    ext y
    unfold k tilt l
    ring
  rw [e,Gibbs.scale] at a
  change Gibbs.free β k ≤ _
  linarith only [a,mul_le_mul_of_nonneg_left h nonneg]

end Thermal.BalanceTest
