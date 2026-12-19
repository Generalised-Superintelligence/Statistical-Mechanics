module

public import Dipolar.LayerMoment

/-!
# The exact vertical sum for two finite columns
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary
open Dipolar.FiniteChange
open Dipolar.FirstBand (s)
open Dipolar.OrdinaryTie (phase read)
open Dipolar.FlipEnergy (link)
open Dipolar.OpenHamiltonian (coupling)
open Dipolar.MixedStripe (columns heights)
open Dipolar.RunSite (price)
open Dipolar.RunEnergy (expense)
open Dipolar.RunLength (E)
open Dipolar.PatternTable (run)
open scoped Classical
open Real
open Dipolar.LayerCount (overlap loss runs)
open Dipolar.LayerMoment (debit)
namespace Dipolar.LayerKernel

def line (J : ℝ) (d : ℤ) := ∑' r : ℤ, coupling J (d,r)
def defect (d : ℤ) (X Y : Finset ℤ) :=
  ∑' k : ℕ, interaction (d,↑(k+1:ℕ)) * loss X Y (k+1)

def pair (J : ℝ) (d : ℤ) (X Y : Finset ℤ) :=
  ∑ t ∈ X, ∑ u ∈ Y, coupling J (d,u-t)

theorem bound (d : ℤ) (X Y : Finset ℤ) : |defect d X Y| ≤ 2 * debit d * runs Y := by
  let f := fun k : ℕ => interaction (d,↑(k+1:ℕ)) * loss X Y (k+1)
  have a : 0 ≤ runs Y := by unfold runs LayerCount.gaps;positivity
  have t := (LayerMoment.finite d).mul_right (2 * runs Y)
  have v (k : ℕ) : ‖f k‖ ≤ LayerMoment.term d k * (2 * runs Y) := by
    unfold f
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (nonnegative _)]
    refine le_trans (mul_le_mul_of_nonneg_left (LayerCount.bound X Y (k+1)) (nonnegative _))
      (le_of_eq ?_)
    simp only [LayerMoment.term,Nat.cast_succ]
    ring
  have z : Summable f := t.of_norm_bounded v
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm z.norm).trans ((z.norm.tsum_le_tsum v t).trans ?_)
  rw [tsum_mul_right]
  linarith only [mul_le_mul_of_nonneg_right (LayerMoment.bound d) a]

theorem both {f : ℤ → ℝ} (t : Summable f) (p : f 0 = 0) :
    ∑' r, f r = ∑' n : ℕ, (f (↑(n+1:ℕ)) + f (-↑(n+1:ℕ))) := by
  have a : Summable (fun n : ℕ => f n) := t.comp_injective Nat.cast_injective
  have b : Summable (fun n : ℕ => f (-(n:ℤ))) :=
    t.comp_injective (neg_injective.comp Nat.cast_injective)
  have e := Summable.tsum_of_nat_of_neg (f:=f) a b
  rw [a.tsum_eq_zero_add,b.tsum_eq_zero_add] at e
  simp only [Int.natCast_zero,neg_zero,p,zero_add,sub_zero] at e
  rw [e,Summable.tsum_add ((summable_nat_add_iff 1).mpr a)
    ((summable_nat_add_iff 1).mpr b)]

theorem sum_form (J : ℝ) (d : ℤ) (X Y : Finset ℤ) :
    HasSum (fun r : ℤ => coupling J (d,r) * overlap X Y r) (pair J d X Y) := by
  have a (t : ℤ) : HasSum (fun r : ℤ => coupling J (d,r) *
        (if t+r ∈ Y then (1:ℝ) else 0)) (∑ u ∈ Y, coupling J (d,u-t)) := by
    rw [← (Equiv.subRight t).hasSum_iff]
    change HasSum (fun u => coupling J (d,u-t) * (if t+(u-t) ∈ Y then (1:ℝ) else 0)) _
    simp only [add_sub_cancel, mul_ite,mul_one,mul_zero]
    have z : HasSum (fun u => if u ∈ Y then coupling J (d,u-t) else 0)
        (∑ u ∈ Y, if u ∈ Y then coupling J (d,u-t) else 0) := hasSum_sum_of_ne_finset_zero (s:=Y)
      (f:=fun u => if u ∈ Y then coupling J (d,u-t) else 0) (by intro u h;simp [h])
    rw [show (∑ u ∈ Y, if u ∈ Y then coupling J (d,u-t) else 0) = _ from
      sum_congr rfl (fun u h => ite_eq_left (e:=0) (t:=coupling J (d,u-t)) h)] at z
    exact z
  simp_rw [LayerCount.formula,mul_sum]
  exact hasSum_sum (s:=X) (fun t _ => a t)

theorem coupling_even (J : ℝ) (d r : ℤ) : coupling J (d,-r) = coupling J (d,r) := by
  simp [OpenHamiltonian.formula,radiusSq];rfl

theorem vertical (J : ℝ) (d : ℤ) (k : ℕ) :
    coupling J (d,↑(k+1:ℕ)) = interaction (d,↑(k+1:ℕ)) -
      if k = 0 ∧ d = 0 then J else 0 := by
  have g : (d,↑(k+1:ℕ)) ∈ OpenHamiltonian.bonds ↔ k = 0 ∧ d = 0 := by
    simp only [OpenHamiltonian.bonds,mem_insert,mem_singleton,Corners.east,Corners.north,Prod.neg_mk,Prod.mk.injEq]
    omega
  simp only [coupling,OpenHamiltonian.exchange,g]

theorem split (J : ℝ) (d : ℤ) (X Y : Finset ℤ) :
    pair J d X Y = line J d * overlap X Y 0 - defect d X Y +
      if d = 0 then J * loss X Y 1 else 0 := by
  let f := fun r : ℤ => coupling J (d,r) * overlap X Y 0 - coupling J (d,r) * overlap X Y r
  have a : HasSum f (line J d * overlap X Y 0 - pair J d X Y) :=
    (((OpenHamiltonian.coupling_sum J).prod_factor d).hasSum.mul_right _).sub (sum_form J d X Y)
  let g := fun k : ℕ => interaction (d,↑(k+1:ℕ)) * loss X Y (k+1)
  have t : Summable g := by
    apply ((LayerMoment.finite d).mul_right (2 * runs Y)).of_norm_bounded
    intro k
    unfold g
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (nonnegative _)]
    refine le_trans (mul_le_mul_of_nonneg_left (LayerCount.bound X Y (k+1)) (nonnegative _))
      (le_of_eq ?_)
    simp only [LayerMoment.term,Nat.cast_succ]
    ring
  let c := if d = 0 then J * loss X Y 1 else 0
  have e (k : ℕ) : f (↑(k+1:ℕ)) + f (-↑(k+1:ℕ)) =
      g k - if k = 0 then c else 0 := by
    unfold f g c
    rw [coupling_even,vertical]
    by_cases h : k = 0
    · subst k
      simp only [true_and,ite_true,LayerCount.loss]
      split <;> ring
    simp only [h,false_and,ite_false,LayerCount.loss]
    ring
  have z := both a.summable (show f 0 = 0 by simp [f])
  have y : Summable (fun k : ℕ => if k = 0 then c else 0) :=
    summable_of_ne_finset_zero (s:={0}) (by simp;grind)
  simp_rw [e] at z
  rw [a.tsum_eq,t.tsum_sub y,tsum_ite_eq] at z
  change line J d * overlap X Y 0 - pair J d X Y = defect d X Y - c at z
  change pair J d X Y = line J d * overlap X Y 0 - defect d X Y + c
  linarith

end Dipolar.LayerKernel
