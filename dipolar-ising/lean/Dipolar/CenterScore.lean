module

public import Dipolar.StripeStencil

/-!
# A reflection-symmetric score

Translate each triangle to the center of its three-by-three
window and average the two central reflections. Invariance
of the measure suffices, without reflection symmetry of the law.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.Neighbours Dipolar.FilterMoments Dipolar.OrdinaryWitness
open Dipolar.LocalTriangle (test planar)
open Dipolar.FirstBand (s)
open scoped Classical
open Dipolar.StripeStencil
open MeasureTheory
namespace Dipolar.CenterScore

def tri (a b c : Site) (x : Config) :=
  1 + spin a x * spin b x + spin a x * spin c x + spin b x * spin c x

def plus (x : Config) := tri (-1,-1) (0,1) (1,0) x + tri (1,-1) (0,1) (-1,0) x
def minus (x : Config) := tri (-1,1) (0,-1) (1,0) x + tri (1,1) (0,-1) (-1,0) x
def price (x : Config) :=
  552 * mismatch x + 65/4 * (plus x + minus x) +
    15 * (defect (shift (-1,0) x) + defect x)

@[fun_prop] theorem tri_cont (a b c : Site) : Continuous (tri a b c) := by unfold tri; fun_prop
@[fun_prop] theorem plus_cont : Continuous plus := by unfold plus; fun_prop
@[fun_prop] theorem minus_cont : Continuous minus := by unfold minus; fun_prop
@[fun_prop] theorem cont : Continuous price := by unfold price; fun_prop

theorem tri_nn (a b c : Site) (x : Config) : 0 ≤ tri a b c x := by
  unfold tri spin
  split_ifs <;> norm_num

theorem nn (x : Config) : 0 ≤ price x := by
  have h := OrdinaryPrice.nearest x
  have p : 0 ≤ plus x := add_nonneg (tri_nn ..) (tri_nn ..)
  have m : 0 ≤ minus x := add_nonneg (tri_nn ..) (tri_nn ..)
  unfold price defect
  positivity

variable {μ : Measure Config} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem average (inv : Invariant μ) (a b c : Site) :
    (∫ x, tri a b c x ∂μ) = ∫ x, test 1 (b-a) (c-a) x ∂μ := by
  rw [← DiscreteSpins.translate inv (test 1 (b-a) (c-a)) a]
  simp only [tri,test,spin_shift,zero_add,sub_add_cancel,one_mul]

theorem reverse (inv : Invariant μ) (u v : Site) :
    (∫ x, test 1 (-u) (-v) x ∂μ) = ∫ x, test 1 u v x ∂μ := by
  rw [LocalTriangle.test_mean inv,LocalTriangle.test_mean inv,Stationary.even inv,Stationary.even inv,
    show -v - -u = -(v-u) by abel,Stationary.even inv]

theorem triangle_mean (inv : Invariant μ) :
    (∫ x, plus x + minus x ∂μ) = 4 * ∫ x, planar 1 1 x ∂μ := by
  unfold plus minus planar
  rw [Corners.add,Corners.add,Corners.add,integral_div,Corners.add,
    average inv,average inv,average inv,average inv] <;> try fun_prop
  have a := reverse inv (1,2) (2,1)
  have b := reverse inv (1,-2) (2,-1)
  norm_num [Prod.mk_sub_mk,Prod.neg_mk] at a b ⊢
  linarith only [a,b]

theorem estimate (inv : Invariant μ) :
    (∫ x, price x ∂μ) = 800 * ∫ x, OrdinaryPrice.price x ∂μ := by
  unfold price OrdinaryPrice.price
  rw [Corners.add,Corners.add,Corners.add (f := fun x => 69/100 * mismatch x + 13/160 * planar 1 1 x),
    Corners.add (f := fun x => 69/100 * mismatch x),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_const_mul,triangle_mean inv,Corners.add,DiscreteSpins.translate inv] <;> try fun_prop
  ring

theorem cost {F : Finset Site} {x y : Config}
    (k : StripeLaw.optimal (s 1) 1 x) (t : Agrees F x y) (A : Finset Site) :
    (∑ i ∈ A, price (shift i y)) ≤ 800 * difference (s 1) F x y := by
  have v (z : Config) : 0 ≤ price z / 800 := div_nonneg (nn _) (by norm_num)
  have m (μ : Measure Config) [IsProbabilityMeasure μ] (inv : Invariant μ) :
      (∫ z, price z / 800 ∂μ) ≤ PlaneEnergy.energy μ (s 1) 0 - StripeEnergy.reference (s 1) 1 := by
    rw [integral_div,estimate inv,mul_div_cancel_left₀ _ (by norm_num : (800:ℝ) ≠ 0)]
    exact OrdinaryPrice.bound inv
  have a := LocalPenalty.transfer StripeCell.preserved
    (fun _ _ inv h => StripeMinimum.sufficient inv (BandCost.chosen (le_refl 1)) h 0)
    k (StripePeierls.periodic k) t (cont.div_const 800) v (fun μ _ inv => m μ inv) A
  rw [← sum_div] at a
  linarith only [a]

end Dipolar.CenterScore
