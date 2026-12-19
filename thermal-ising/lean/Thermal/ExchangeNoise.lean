module

public import Thermal.ExchangeTest

/-!
# A positive frequency of aligned crosses

The one-site exchange signal equals two on an aligned five-spin
cross. A uniform lower bound for that event follows by resampling the
five spins, irrespective of the exterior or the phase.
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open Thermal.Specification Thermal.SquareSignal Thermal.BlockSupport Thermal.Pure
open Thermal.ExchangeTest

namespace Thermal.ExchangeNoise

variable {β J : ℝ} {μ : Law Plane}

def cross (i : Plane) := insert i (steps.image (fun z => i - z))

def floorProb (β J : ℝ) := exp (-(10 * β * normRow J)) / 32

theorem positive (β J : ℝ) : 0 < floorProb β J := by unfold floorProb; positivity

theorem row_pos (J : ℝ) : 0 ≤ normRow J := tsum_nonneg fun _ => abs_nonneg _

theorem bound (J : ℝ) (A : Finset Plane) (x : State) :
    |energy (dipolar J) A x| ≤ A.card * normRow J := by
  let P := dipolar J
  have h (i : Plane) : |row P i x - (∑ j ∈ A, bond P x i j) / 2| ≤ normRow J := by
    have e := row_error P A i x
    rw [sum_row] at e
    have u : 0 ≤ ∑ j ∈ A, |P.K i j| := sum_nonneg fun _ _ => abs_nonneg _
    have p := abs_le.mp (bounded J i x)
    rw [abs_le]
    constructor
    · linarith only [(abs_le.mp e).1,u,p.1]
    · linarith only [(abs_le.mp e).2,u,p.2]
  rw [energy,sum_div,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := A) (fun i _ => h i)

theorem card (i : Plane) : (cross i).card ≤ 5 := by
  have h := card_image_le (s := steps) (f := fun z => i - z)
  rw [four] at h
  exact (card_insert_le ..).trans (by omega)

theorem weight (temp : 0 < β) (J : ℝ) (i : Plane) (η : State) (y : Config (cross i)) :
    floorProb β J ≤ prob (dipolar J) β (cross i) η y := by
  let m := mass (dipolar J) β (cross i) η
  have h (z : Config (cross i)) :
      |energy (dipolar J) (cross i) (patch (cross i) η z)| ≤ 5 * normRow J :=
    (bound ..).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card i) (row_pos J))
  have r (z) : m z ≤ exp (10 * β * normRow J) * m y := by
    unfold m mass
    rw [← exp_add,exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_left (abs_le.mp (h z)).1 temp.le,
      mul_le_mul_of_nonneg_left (abs_le.mp (h y)).2 temp.le]
  have c : (Fintype.card (Config (cross i)) : ℝ) ≤ 32 := by
    have a : Fintype.card (Config (cross i)) ≤ 32 := by
      unfold Config
      rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (card i)
    exact_mod_cast a
  have s : ∑ z, m z ≤ 32 * (exp (10 * β * normRow J) * m y) := by
    have a := sum_le_sum (s := univ) (fun z _ => r z)
    rw [sum_const,nsmul_eq_mul,card_univ] at a
    exact a.trans (mul_le_mul_of_nonneg_right c (mul_nonneg (exp_pos _).le (mass_pos ..).le))
  change floorProb β J ≤ m y / ∑ z, m z
  rw [floorProb,exp_neg,le_div_iff₀ (sum_pos (fun z _ => mass_pos ..) univ_nonempty)]
  refine (mul_le_mul_of_nonneg_left s (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

theorem aligned (i : Plane) (η : State) :
    test i (patch (cross i) η (fun _ => false)) = 2 := by
  have r (j) (hj : j ∈ cross i) : patch (cross i) η (fun _ => false) j = false := by
    simp [patch,hj]
  have e (z : Plane) (hz : z ∈ steps) :
      Cuts.pair (patch (cross i) η (fun _ => false)) i (i-z) = 1 := by
    rw [Cuts.pair,Cuts.sign,Cuts.sign,r i (mem_insert_self ..),
      r (i-z) (mem_insert_of_mem (mem_image_of_mem _ hz))]
    norm_num
  rw [test,signal,sum_congr rfl e,sum_const,four]
  norm_num

theorem frequency (temp : 0 < β) (law : IsGibbs (dipolar J) β μ) (i : Plane) :
    4 * floorProb β J ≤ ∫ x, (test i x)^2 ∂(μ : Measure State) := by
  let f := fun x => test i x ^ 2
  have cf : Continuous f := (cont i).pow 2
  rw [law (cross i) f cf]
  have r (η : State) : 4 * floorProb β J ≤ resample (dipolar J) β (cross i) f η := by
    let y : Config (cross i) := fun _ => false
    unfold resample
    apply le_trans _ (single_le_sum (f := fun z =>
      prob (dipolar J) β (cross i) η z * f (patch (cross i) η z))
      (fun z _ => mul_nonneg (prob_pos ..).le (sq_nonneg _)) (mem_univ y))
    unfold f y
    rw [aligned]
    linarith only [weight temp J i η (fun _ => false)]
  have h := integral_mono (μ := (μ : Measure State)) (integrable_const _)
    ((continuous_resample (dipolar J) β (cross i) cf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) r
  simpa only [integral_const,probReal_univ,one_smul] using h

end Thermal.ExchangeNoise
