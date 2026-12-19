module

public import Thermal.ExchangeNoise

/-!
# Strict increase of the exchange signal

For two distinct exchanges the entire intervals of stationary Gibbs
responses are strictly ordered. The bound comes from testing a
five-spin event in the spin-flip equations. It holds through coexistence
points, including any point where the pressure is not differentiable.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology
open Thermal.Specification Thermal.SquareSignal Thermal.BlockSupport Thermal.Pure
open Thermal.ExchangeTest Thermal.ExchangeNoise Thermal.BalanceTest
open Thermal.TiltedDensity Thermal.StationaryResponse Thermal.Grid

namespace Thermal.ExchangeStrict

variable {β J K t : ℝ} {μ ν : Law Plane}

def reward (β J K : ℝ) := 16 * β * exp (-(2 * β * normRow K)) * floorProb β J

theorem positive (temp : 0 < β) (J K : ℝ) : 0 < reward β J K :=
  mul_pos (by positivity) (ExchangeNoise.positive ..)

theorem gain (temp : 0 < β) (o : J ≤ K) (i : Plane) (x : State) :
    4 * β * exp (-(2 * β * normRow K)) * (K-J) * (test i x)^2 ≤
      exp (2 * β * row (dipolar J) i x) * test i x -
      exp (2 * β * row (dipolar K) i x) * test i x := by
  have eq : rowGain (dipolar J) (dipolar K) i x = (K-J) * signal x i :=
    gain_eq (s := 3) (by norm_num) J K i x
  rw [rowGain] at eq
  by_cases h : signal x i ≤ 0
  · simp [test,max_eq_right h]
  have d := le_of_not_ge h
  let u := 2 * β * row (dipolar J) i x
  let v := 2 * β * row (dipolar K) i x
  have a : u-v = 4 * β * (K-J) * test i x := by
    unfold u v test
    rw [max_eq_left d]
    linear_combination 4 * β * eq
  have q : exp (-(2 * β * normRow K)) ≤ exp v := by
    apply exp_le_exp.mpr
    unfold v
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (abs_le.mp (bounded K i x)).1 (by positivity)
  have b := mul_le_mul_of_nonneg_right (add_one_le_exp (u-v)) (exp_pos v).le
  rw [← exp_add,sub_add_cancel] at b
  have c : 0 ≤ u-v := by
    rw [a]
    exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr o)) (size i x).1
  have r : (u-v) * exp (-(2 * β * normRow K)) ≤ exp u - exp v :=
    (mul_le_mul_of_nonneg_left q c).trans (by linarith only [b])
  rw [a] at r
  have s := mul_le_mul_of_nonneg_right r (size i x).1
  unfold u v at s
  linarith only [s]

theorem expected (temp : 0 < β) (o : J ≤ K) (law : At β J μ) (i : Plane) :
    reward β J K * (K-J) ≤
      ∫ x, charge (dipolar K) β test i x ∂(μ : Measure State) := by
  let m := (μ : Measure State)
  have b (R : ℝ) : Integrable (fun x => exp (2 * β * row (dipolar R) i x) * test i x) m :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_row (dipolar R) i))).mul
      (cont i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let r := 4 * β * exp (-(2 * β * normRow K)) * (K-J)
  have a : 0 ≤ r := mul_nonneg (by positivity) (sub_nonneg.mpr o)
  have z := integral_mono
    ((((cont i).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul r)
    ((b J).sub (b K)) (gain temp o i)
  simp only [Pi.sub_apply,integral_const_mul,integral_sub (b J) (b K)] at z
  have hf : Integrable (fun x => test i (Specification.flip i x)) m :=
    ((cont i).comp (continuous_flip i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold m at *
  unfold charge
  rw [integral_sub hf (b K),
      balance law.1 i _ (cont i)]
  simp only [Pi.pow_apply] at z
  apply le_trans _ z
  have w := mul_le_mul_of_nonneg_left (frequency temp law.1 i) a
  unfold reward r at *
  linarith only [w]

def penalty (β K : ℝ) := 2 * β * max (ExchangeTest.cost β K) 0

theorem support (temp : 0 < β) (o : J ≤ K) (law : At β J μ) (nonneg : 0 ≤ t) :
    pressureLimit 2 3 J β 0 + ((K-J) * response μ + t * (reward β J K * (K-J))) ≤
      pressureLimit 2 3 K β 0 + penalty β K * t^2 := by
  rw [penalty,show 2 * β * max (ExchangeTest.cost β K) 0 =
        β * max (ExchangeTest.cost β K) 0 * 2 by ring]
  refine BalanceGap.limit (by norm_num : ((2:ℕ):ℝ) < 3) test law.1 temp nonneg
    ExchangeTest.cont size (osc temp K) fun i => ?_
  have a : rowGain (dipolar J) (dipolar K) i = fun x => (K-J) * signal x i :=
    funext (gain_eq (s := 3) (by norm_num) J K i)
  have c : Continuous (charge (dipolar K) β test i) :=
    ((cont i).comp (continuous_flip i)).sub
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_row (dipolar K) i))).mul (cont i))
  have u : Continuous (fun x => (K-J) * signal x i) :=
    continuous_const.mul (TiltedBudget.continuous_signal i)
  have w : Continuous (fun x => t * charge (dipolar K) β test i x) := continuous_const.mul c
  change _ ≤ ∫ x, rowGain (dipolar J) (dipolar K) i x +
    t * charge (dipolar K) β test i x ∂(μ : Measure State)
  rw [a,integral_add (u.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (w.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_const_mul,integral_const_mul,signal_mean law.2]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (expected temp o law i) nonneg)

theorem tangent (temp : 0 < β) (law : At β J μ) (K : ℝ) :
    pressureLimit 2 3 J β 0 + (K-J) * response μ ≤ pressureLimit 2 3 K β 0 := by
  refine ExchangeBox.thermodynamic_support (by norm_num : ((2:ℕ):ℝ) < 3) J temp law.1
    (fun _ => (K-J) * response μ) (fun i => ?_) tendsto_id ?_
  · simp only [gain_eq,integral_const_mul,signal_mean law.2,le_refl]
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n h
    simp only [ExchangeBox.average,id_eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Grid.count]
    exact (mul_div_cancel_left₀ _ (by positivity)).symm

def slope (β J K : ℝ) := (reward β J K)^2 / (4 * (1 + penalty β K))

theorem penalty_nonneg (temp : 0 < β) (K : ℝ) : 0 ≤ penalty β K :=
  mul_nonneg (by positivity) (le_max_right ..)

theorem slope_pos (temp : 0 < β) (J K : ℝ) : 0 < slope β J K :=
  div_pos (pow_pos (positive temp J K) _) (mul_pos (by norm_num)
    (add_pos_of_pos_of_nonneg one_pos (penalty_nonneg temp K)))

theorem quadratic (temp : 0 < β) (o : J ≤ K) (law : At β J μ) :
    pressureLimit 2 3 J β 0 + (K-J) * response μ + slope β J K * (K-J)^2 ≤
      pressureLimit 2 3 K β 0 := by
  let t := reward β J K * (K-J) / (2 * (1 + penalty β K))
  have p : 0 < 1 + penalty β K := add_pos_of_pos_of_nonneg one_pos (penalty_nonneg temp K)
  have a : 0 ≤ t :=
    div_nonneg (mul_nonneg (positive temp J K).le (sub_nonneg.mpr o)) (by positivity)
  have b : slope β J K * (K-J)^2 = t * (reward β J K * (K-J)) - (1 + penalty β K) * t^2 := by
    unfold slope t
    field_simp
    ring
  rw [b]
  linarith only [support temp o law a,sq_nonneg t]

theorem increase (temp : 0 < β) (o : J < K) (a : At β J μ) (b : At β K ν) :
    response μ + slope β J K * (K-J) ≤ response ν := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr o)
  linarith only [quadratic temp o.le a,tangent temp b J]

theorem strict (temp : 0 < β) (o : J < K) (a : At β J μ) (b : At β K ν) :
    response μ < response ν :=
  lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos (slope_pos temp J K) (sub_pos.mpr o)))
    (increase temp o a b)

theorem unique (temp : 0 < β) (a : At β J μ) (b : At β K ν)
    (h : response μ = response ν) : J = K := by
  rcases lt_trichotomy J K with l | e | r
  · exact False.elim ((strict temp l a b).ne h)
  · exact e
  · exact False.elim ((strict temp r b a).ne h.symm)

end Thermal.ExchangeStrict
