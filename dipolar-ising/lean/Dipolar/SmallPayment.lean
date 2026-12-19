module

public import Dipolar.SmallPrice

/-!
# Payment from the first three axial layers and one long triangle
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary
open Dipolar.LocalTranslation (Covers move)
open Dipolar.LocalTriangle (test change planar localCost)
open Dipolar.MixedTile (tile)
open Dipolar.SmallScan (corner ax bx cx edge inner)
open Dipolar.EdgeIntervals (unit)
open Dipolar.SmallMarks (grid Candidate)
open Dipolar.Stencil (weights)
open Dipolar.FiniteWeights
open Dipolar.HermiteWeights (H long)
open scoped Classical
open Dipolar.SmallPrice
open Dipolar.StencilBounds (credit)
open Dipolar.MixedAxis (reserve angles)
open Dipolar.FiniteChange
open Dipolar.OrdinaryTie (phase)
open Dipolar.RectangleFlip (reversal)
namespace Dipolar.SmallPayment

variable {h w i : ℕ} {A : Finset Site} {y : Config}

def rate (h i : ℕ) := if i = 1 then ax h else if i = 2 then bx h else if i = 3 then cx h else 0
def scale (h : ℕ) := if h = 3 then 54148 else if h = 4 then 35866 else 0

theorem coefficient (p : 3 ≤ h) (q : h ≤ 5) (t : i ∈ Ico 1 h) :
    (rate h i:ℝ)/4 ≤ unit * reserve h i := by
  obtain ⟨x,r⟩ := mem_Ico.mp t
  interval_cases h
  · refine le_trans ?_ (StencilBounds.budget data3 i)
    rw [div_le_iff₀ (by norm_num)]
    have e : (rate 3 i:ℤ) ≤ credit 3 weights3 i * 4 := by interval_cases i <;> decide +kernel
    exact_mod_cast e
  · refine le_trans ?_ (StencilBounds.budget data4 i)
    rw [div_le_iff₀ (by norm_num)]
    have e : (rate 4 i:ℤ) ≤ credit 4 weights4 i * 4 := by interval_cases i <;> decide +kernel
    exact_mod_cast e
  · refine le_trans ?_ (StencilBounds.budget data5 i)
    rw [div_le_iff₀ (by norm_num)]
    have e : (rate 5 i:ℤ) ≤ credit 5 weights5 i * 4 := by interval_cases i <;> decide +kernel
    exact_mod_cast e

theorem planar_bound (p : 3 ≤ h) (q : h ≤ 5) (x : Config) :
    (scale h:ℝ) * angle h x ≤ unit * angles h x := by
  by_cases b : h = 5
  · rw [b,show scale 5 = 0 by decide,Nat.cast_zero,zero_mul]
    exact mul_nonneg Stencil.positive.le (MixedAxis.angles_nn ..)
  have k : h+1 ∈ long h := by rw [long,mem_Ico];omega
  have d : angle h x =
      planar (TriangleLift.small (TriangleLift.split h) (h+1)) (TriangleLift.split h (h+1)) x := by
    rcases (show h = 3 ∨ h = 4 by omega) with rfl|rfl <;> rfl
  have g : (scale h:ℝ) ≤ unit * H h (h+1) := by
    rcases (show h = 3 ∨ h = 4 by omega) with rfl|rfl
    · exact (data3.weights 4 (by decide) (by decide)).1
    · exact (data4.weights 5 (by decide) (by decide)).1
  refine le_trans (mul_le_mul_of_nonneg_right g (show 0 ≤ angle h x from
    (SmallPrice.match_pair h).nn x)) ?_
  rw [d,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ Stencil.positive.le
  refine single_le_sum (f:=fun i => H h i * planar
    (TriangleLift.small (TriangleLift.split h) i) (TriangleLift.split h i) x) ?_ k
  intro i hi
  exact mul_nonneg (HermiteWeights.positive _ (by have := (mem_Ico.mp hi).1;omega))
    (div_nonneg (add_nonneg (LocalTriangle.test_nn (.inl rfl) _ _ _)
      (LocalTriangle.test_nn (.inl rfl) _ _ _)) (by norm_num))

theorem aligned (p : 3 ≤ h) (q : h ≤ 5) (x : Config) :
    total h change angle x ≤ unit * localCost h x := by
  have e : total h change angle x = (∑ i ∈ Ico 1 h, (rate h i:ℝ)/4 * change i x) +
      (scale h:ℝ) * angle h x := by
    interval_cases h <;> norm_num [total,rate,scale,ax,bx,cx,sum_Ico_eq_sum_range,sum_range_succ]
  rw [e,localCost,MixedAxis.layers_sum,mul_add,mul_sum]
  refine add_le_add (sum_le_sum fun i t => ?_) (planar_bound p q x)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (coefficient p q t) ((align i).nn x)

theorem coverage (c : Candidate h w A) (v : reversal (phase w) y A) (F : Finset Site) :
    ∑ i ∈ F, price h (shift i y) ≤ (SmallScan.limit h:ℝ) := by
  have p := c.lo
  have k := c.width
  have a : Agrees A (phase w) y := fun i t => not_ne_iff.mp (mt (v i).mp t)
  have u := Stencil.signs (grid h)
  have j := (relocate h).trans (LocalTranslation.pointwise
    (fun x => mul_nonneg Stencil.positive.le (LocalTriangle.cost_nn h x)) (aligned p c.hi))
  have r := j.add (LocalTranslation.pointwise
    (fun x => mul_nonneg Stencil.positive.le (MixedBudget.nn u x)) (mixed p c.hi))
  obtain ⟨T,t⟩ := r.bound y F
  obtain ⟨-,d⟩ := SmallMarks.valid p c.hi
  have z := MixedBudget.bound (by omega : 1 ≤ h) k u d a T
  rw [RunEnergy.energy (by omega) a v] at z
  refine t.trans (le_trans ?_ (SmallExchange.cutoff p c.hi).le)
  simpa only [mul_sum,mul_add] using mul_le_mul_of_nonneg_left
    (z.trans c.cheap) Stencil.positive.le

end Dipolar.SmallPayment
