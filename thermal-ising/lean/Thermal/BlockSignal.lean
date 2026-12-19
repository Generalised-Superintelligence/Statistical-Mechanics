module

public import Thermal.PressureInterval

/-!
# Measuring the exchange signal on one growing square

The weight ratio between two physical conditional distributions bounds
the mean overshoot of a pressure secant. The exterior can be arbitrary.
The estimate holds even if a phase transition occurs between the two
exchanges.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Finset Filter Topology
open Thermal.Specification Thermal.SquareSignal Thermal.Pure Thermal.BlockSupport
open Thermal.Mixing Thermal.TiltedBudget Thermal.Grid

namespace Thermal.BlockSignal

variable {β J K : ℝ} {μ : Law Plane}

def offset (β J K : ℝ) (A : Finset Plane) :=
  Gibbs.free β (freeScore (dipolar K) A) - Gibbs.free β (freeScore (dipolar J) A)
    + BalanceGap.boundaryCost (dipolar J) (dipolar K) A

def excess (β J K : ℝ) (A : Finset Plane) (x : State) :=
  max (β * ((K-J) * field A x - offset β J K A)) 0

theorem log_weight {Ω : Type} [Fintype Ω] [Nonempty Ω] (temp : 0 < β)
    (h : Ω → ℝ) (x : Ω) :
    Gibbs.weight β h x = exp (β * (h x - Gibbs.free β h)) := by
  rw [Gibbs.weight,Gibbs.free,mul_sub,mul_div_cancel₀ _ temp.ne',exp_sub,exp_log (Gibbs.Zpos ..)]

theorem comparison (temp : 0 < β) (J K : ℝ) (A : Finset Plane) (η : State) (x : Config A) :
    prob (dipolar J) β A η x * excess β J K A (patch A η x) ≤ prob (dipolar K) β A η x := by
  let s := fun R => pinnedScore (dipolar R) A η
  let f := fun R => freeScore (dipolar R) A
  let L := fun R => leak (dipolar R) A
  have h (R : ℝ) (y : Config A) : |s R y - f R y| ≤ L R := by
    simpa only [inside_patch] using! inside_error (dipolar R) A (patch A η y)
  have r (R : ℝ) := abs_le.mp (Grid.free_lipschitz (s R) (f R) temp (h R))
  let z := fun R => β * (s R x - Gibbs.free β (s R))
  have u : β * ((K-J) * field A (patch A η x) - offset β J K A) ≤ z K - z J := by
    have a := TiltedBudget.row J K A (patch A η x)
    rw [gain,inside_patch,inside_patch] at a
    change (K-J) * _ ≤ f K x - f J x + (L J + L K)/2 at a
    unfold z
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ temp.le
    change (K-J) * _ - (Gibbs.free β (f K) - Gibbs.free β (f J) + 5*(L J+L K)/2) ≤ _
    linarith only [a,(abs_le.mp (h K x)).1,(abs_le.mp (h J x)).2,(r K).2,(r J).1]
  rw [weights,weights,log_weight temp,log_weight temp]
  change exp (z J) * _ ≤ exp (z K)
  apply le_trans (b := exp (z J) * exp (z K - z J))
  · exact mul_le_mul_of_nonneg_left (max_le (u.trans
      (by linarith only [add_one_le_exp (z K - z J)])) (exp_pos _).le) (exp_pos _).le
  · rw [← exp_add,add_sub_cancel]

theorem bound (temp : 0 < β) (law : IsGibbs (dipolar J) β μ) (K : ℝ) (A : Finset Plane) :
    (∫ x, excess β J K A x ∂(μ : Measure State)) ≤ 1 := by
  have c : Continuous (excess β J K A) :=
    (continuous_const.mul ((continuous_const.mul (continuous_field A)).sub
      continuous_const)).max continuous_const
  rw [law A _ c]
  refine (integral_mono
    ((continuous_resample _ _ _ c).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (integrable_const (1:ℝ)) (fun η => ?_)).trans ?_
  · exact (sum_le_sum (s := univ) (fun x _ => comparison temp J K A η x)).trans
      (prob_sum ..).le
  · rw [integral_const,probReal_univ,one_smul]

def price (β J K : ℝ) (n : ℕ) :=
  β * offset β J K (ExchangeBox.cube 2 n) / BulkDensity.volume n

def overrun (β J K : ℝ) (n : ℕ) (x : State) :=
  max (β * (K-J) * LocalSignal.read n x - price β J K n) 0

theorem cont (β J K : ℝ) (n : ℕ) : Continuous (overrun β J K n) :=
  ((continuous_const.mul (LocalSignal.cont n)).sub continuous_const).max continuous_const

theorem normalized (temp : 0 < β) (law : IsGibbs (dipolar J) β μ) (K : ℝ) (n : ℕ) :
    (∫ x, overrun β J K n x ∂(μ : Measure State)) ≤ 1 / BulkDensity.volume n := by
  have v : 0 ≤ BulkDensity.volume n := by rw [BulkDensity.vol]; positivity
  have e (x) : overrun β J K n x =
      excess β J K (ExchangeBox.cube 2 n) x / BulkDensity.volume n := by
    rw [excess, ← max_div_div_right v, zero_div,field,ExchangeBox.sum_cube,
      overrun,price,LocalSignal.read,ExchangeBox.average]
    unfold BulkDensity.volume
    congr 1
    ring
  simp_rw [e]
  rw [integral_div]
  exact div_le_div_of_nonneg_right (bound temp law K _) v

theorem price_limit (temp : 0 < β) (J K : ℝ) :
    Tendsto (price β J K) atTop (𝓝 (Periodic.pressure 3 β K - Periodic.pressure 3 β J)) := by
  have h := (by norm_num : ((2:ℕ):ℝ)<3)
  have e := (((ExchangeBox.free_limit h K temp).sub (ExchangeBox.free_limit h J temp)).add
    ((((ExchangeBox.leak_limit h J).add (ExchangeBox.leak_limit h K)).const_mul 5).div_const 2)).const_mul β
  rw [add_zero,mul_zero,zero_div,add_zero,mul_sub] at e
  apply e.congr'
  refine Eventually.of_forall fun n => ?_
  rw [price,offset,BalanceGap.boundaryCost,mul_div_assoc,add_div,sub_div,
    div_right_comm _ (2:ℝ),mul_div_assoc 5,add_div]
  rfl

theorem volume_limit : Tendsto (fun n => 1 / BulkDensity.volume n) atTop (𝓝 0) := by
  refine tendsto_const_nhds.div_atTop ?_
  rw [show BulkDensity.volume = fun n : ℕ => (n:ℝ)^2 from funext BulkDensity.vol]
  exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem vanishing (temp : 0 < β) (law : IsGibbs (dipolar J) β μ) (K : ℝ) :
    Tendsto (fun n => ∫ x, overrun β J K n x ∂(μ : Measure State)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds volume_limit
    (fun _ => integral_nonneg fun _ => le_max_right _ _) (normalized temp law K)

end Thermal.BlockSignal
