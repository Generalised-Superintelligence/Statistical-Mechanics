module

public import Dipolar.SecondShapes

/-!
# A double telescoping estimate between two ordered intervals
-/

@[expose] public section
open Dipolar.SecondLevels (Span flag height bit)
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary
open Dipolar.OrdinaryTie (phase)
open Dipolar.PatternTable (run)
open Dipolar.RectangleFlip (boxAt)
open Dipolar.FirstBand (s)
open Dipolar.OpenHamiltonian (coupling exchange nearest)
open Dipolar.FlipEnergy (link)
open Dipolar.RunEnergy (expense U)
open Dipolar.SecondShapes (slab narrow wide)
open scoped Classical
namespace Dipolar.SecondTail

/- For separation n+1 the coefficient is bounded by the second difference
of cap. The special value at zero uses the horizontal separation too.
After summation over both runs the entire debit is at most cap 0. -/
def cap (n : ℕ) : ℝ := if n = 0 then 111/100 else 1/(2*n)
def drop (n : ℕ) := cap n - cap (n+1)
def weight (n : ℕ) := drop n - drop (n+1)

theorem nonnegative (n : ℕ) : 0 ≤ cap n := by unfold cap;split <;> positivity

theorem decreasing (n : ℕ) : 0 ≤ drop n := by
  by_cases h : n = 0
  · norm_num [h,drop,cap]
  have t : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  simp only [drop,cap,h,ite_false,Nat.succ_ne_zero,Nat.cast_add,Nat.cast_one,sub_nonneg]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem mass (r t : ℕ) : (∑ i ∈ range r, ∑ j ∈ range t, weight (i+j)) ≤ 111/100 := by
  calc
    _ ≤ ∑ i ∈ range r, drop i := by
      refine sum_le_sum fun i _ => ?_
      have h := sum_range_sub' (fun j => drop (i+j)) t
      simp only [← Nat.add_assoc,Nat.add_zero] at h
      rw [show (∑ j ∈ range t, weight (i+j)) = _ from h]
      exact sub_le_self _ (decreasing _)
    _ ≤ 111/100 := by
      unfold drop
      rw [sum_range_sub']
      exact sub_le_self _ (nonnegative _)

theorem cube {n : ℕ} (a : 0 < n) : 1/((n:ℝ)+1)^3 ≤ weight n := by
  have t : (0:ℝ) < n := by exact_mod_cast a
  simp only [weight,drop,cap,ne_of_gt a,ite_false,Nat.succ_ne_zero,Nat.cast_add,Nat.cast_one]
  field_simp
  nlinarith

theorem radial (n : ℕ) {d : ℝ} (a : 1+((n:ℝ)+1)^2 ≤ d) :
    d ^ (-(3/2:ℝ)) ≤ weight n := by
  by_cases h : n = 0
  · subst n
    have k := (ExactPowers.enclosure 2).2
    have v : ExactPowers.down 2 = 353553390 := by decide +kernel
    rw [v,ExactPowers.power] at k
    norm_num [ExactPowers.scale] at k
    refine le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<2)
      (by norm_num at a;exact a) (by norm_num : -(3/2:ℝ) ≤ 0)) ?_
    norm_num [weight,drop,cap]
    linarith only [k]
  refine (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < ((n:ℝ)+1)^2)
    (by linarith only [a] : ((n:ℝ)+1)^2 ≤ d) (by norm_num : -(3/2:ℝ) ≤ 0)).trans ?_
  rw [GaussianMoment.value (by positivity),Real.sqrt_sq (by positivity)]
  exact le_trans (le_of_eq (by field_simp)) (cube (Nat.pos_of_ne_zero h))

theorem tail {i j : Site} {n : ℕ} (p : i.1 ≠ j.1) (q : (n:ℤ)+1 ≤ j.2-i.2)
    (x : Config) (J : ℝ) : -weight n ≤ link x J i j := by
  have l : (1:ℝ) ≤ ((j.1:ℝ)-i.1)^2 := by
    rcases lt_or_gt_of_ne p with t|t
    · have r : (i.1:ℝ)+1 ≤ j.1 := by exact_mod_cast (show i.1+1 ≤ j.1 by omega)
      nlinarith
    have r : (j.1:ℝ)+1 ≤ i.1 := by exact_mod_cast (show j.1+1 ≤ i.1 by omega)
    nlinarith
  have z : (n:ℝ)+1 ≤ (j.2:ℝ)-i.2 := by exact_mod_cast q
  have a : 1+((n:ℝ)+1)^2 ≤ radiusSq (j-i) := by
    simp only [radiusSq,Prod.fst_sub,Prod.snd_sub,Int.cast_sub]
    exact add_le_add l (pow_le_pow_left₀ (by positivity) z _)
  have b : 1 < radiusSq (j-i) := lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) a
  have t : interaction (j-i) ≤ weight n := radial n a
  have v : 0 ≤ interaction (j-i) := Real.rpow_nonneg (by linarith only [b]) _
  rw [link,coupling,exchange,ite_eq_right (mt (nearest _).mp b.ne'),sub_zero]
  unfold spin
  split_ifs <;> linarith

end Dipolar.SecondTail
