module

public import Thermal.BalanceGap
public import Thermal.StationaryResponse

/-!
# A local test of a change in exchange

At a site with positive exchange signal the flip weight is strictly
decreasing in the exchange. Use the positive part of the signal as a
nonnegative test. Far from a changed spin the only term affected is
the exponential of the local field, with an absolutely summable cost.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Specification Thermal.SquareSignal Thermal.BalanceTest

namespace Thermal.ExchangeTest

def test (i : Plane) (x : State) := max (signal x i) 0

def normRow (K : ℝ) := ∑' z, |Grid.physical 2 3 K z|

def cap (β K : ℝ) := exp (2 * β * normRow K)

def near (i : Plane) := insert i (steps.image (fun z => i + z))

variable {i j : Plane} {β K : ℝ}

theorem size (i : Plane) (x : State) : test i x ∈ Set.Icc (0:ℝ) 2 :=
  ⟨le_max_right ..,max_le (abs_le.mp (ExchangeError.two x i)).2 (by norm_num)⟩

theorem cont (i : Plane) : Continuous (test i) :=
  (TiltedBudget.continuous_signal i).max continuous_const

theorem sum_row (K : ℝ) (i : Plane) :
    (∑' j, |(dipolar K).K i j|) = normRow K :=
  (Equiv.subLeft i).tsum_eq (fun z => |Grid.physical 2 3 K z|)

theorem bounded (K : ℝ) (i : Plane) (x : State) :
    |row (dipolar K) i x| ≤ normRow K := by
  rw [← sum_row K i,← Real.norm_eq_abs]
  simpa only [bond_norm] using! norm_tsum_le_tsum_norm (summable_bond (dipolar K) x i).norm

theorem upper (temp : 0 < β) (K : ℝ) (i : Plane) (x : State) :
    exp (2 * β * row (dipolar K) i x) ≤ cap β K :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp (bounded K i x)).2 (by positivity))

theorem changed (h : j ≠ i) (x : State) (K : ℝ) :
    row (dipolar K) j (Specification.flip i x) - row (dipolar K) j x =
      -2 * bond (dipolar K) x i j := by
  let P := dipolar K
  rw [row,row,← (summable_bond _ _ _).tsum_sub (summable_bond _ _ _)]
  rw [tsum_eq_single i (fun k hk => by simp [bond,Cuts.sign,Specification.flip,h,hk])]
  change bond P (Specification.flip i x) j i - bond P x j i = -2 * bond P x i j
  unfold bond Cuts.sign Specification.flip
  rw [P.sym j i]
  simp only [h,ite_false,ite_true]
  cases x i <;> cases x j <;> norm_num <;> ring

theorem same (h : j ∉ near i) (x : State) :
    test j (Specification.flip i x) = test j x := by
  have a : j ≠ i := fun e => h (mem_insert.mpr (Or.inl e))
  unfold test signal
  congr 2
  refine sum_congr rfl fun z hz => ?_
  have c : j - z ≠ i := fun e => h
    (mem_insert.mpr (Or.inr (mem_image.mpr ⟨z,hz,(sub_eq_iff_eq_add.mp e).symm⟩)))
  simp [Cuts.pair,Cuts.sign,Specification.flip,a,c]

theorem far (temp : 0 < β) (K : ℝ) (h : j ∉ near i) (x : State) :
    charge (dipolar K) β test j x - charge (dipolar K) β test j (Specification.flip i x) ≤
      8 * β * cap β K * |(dipolar K).K i j| := by
  have a : j ≠ i := fun e => h (mem_insert.mpr (Or.inl e))
  have commute : Specification.flip j (Specification.flip i x) =
      Specification.flip i (Specification.flip j x) := by
    ext k
    by_cases b : k = j
    · subst k; simp [Specification.flip,a]
    · simp [Specification.flip,b]
  let u := 2 * β * row (dipolar K) j x
  let v := 2 * β * row (dipolar K) j (Specification.flip i x)
  have d : v - u ≤ 4 * β * |(dipolar K).K i j| := by
    have b := (abs_le.mp (show |bond (dipolar K) x i j| ≤ |(dipolar K).K i j| by
      rw [← Real.norm_eq_abs,bond_norm])).1
    unfold v u
    rw [← mul_sub,changed a]
    nlinarith only [mul_le_mul_of_nonneg_left b temp.le]
  have b : exp v - exp u ≤ 4 * β * |(dipolar K).K i j| * cap β K := by
    apply le_trans (b := (v-u) * exp v)
    · have w := mul_le_mul_of_nonneg_right (add_one_le_exp (u-v)) (exp_pos v).le
      rw [← exp_add,sub_add_cancel] at w
      linarith only [w]
    · exact mul_le_mul d (upper temp K _ _) (exp_pos _).le (by positivity)
  rw [charge,charge,commute,same h,same h]
  have s := mul_le_mul b (size j x).2 (size j x).1
    (show 0 ≤ 4 * β * |(dipolar K).K i j| * cap β K by unfold cap; positivity)
  unfold u v at s
  linarith only [s]

def cost (β K : ℝ) := 5 * (2 + 2 * cap β K) + 8 * β * cap β K * normRow K

theorem finite (temp : 0 < β) (K : ℝ) (j : Plane) (x : State) :
    charge (dipolar K) β test j x ∈ Set.Icc (-(2 * cap β K)) 2 := by
  have a := mul_le_mul (upper temp K j x) (size j x).2 (size j x).1 (by unfold cap; positivity)
  have b := mul_nonneg (exp_pos (2 * β * row (dipolar K) j x)).le (size j x).1
  rw [Set.mem_Icc,charge]
  constructor
  · linarith only [a,(size j (Specification.flip j x)).1]
  · linarith only [b,(size j (Specification.flip j x)).2]

theorem osc (temp : 0 < β) (K : ℝ) (A : Finset Plane) (i : Plane) (x : State) :
    total (dipolar K) β test A x - total (dipolar K) β test A (Specification.flip i x)
      ≤ cost β K := by
  let a := 2 + 2 * cap β K
  let b := 8 * β * cap β K
  have u : 0 ≤ a := by unfold a cap; positivity
  have w : 0 ≤ b := by unfold b cap; positivity
  have l : (∑ j ∈ A, if j ∈ near i then a else 0) ≤ 5 * a := by
    have c : (A ∩ near i).card ≤ 5 := by
      apply (card_le_card inter_subset_right).trans
      exact (card_insert_le ..).trans (by
        have s := card_image_le (s := steps) (f := fun z => i + z)
        rw [four] at s
        omega)
    rw [sum_ite_mem _ _ (fun _ => a),sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast c) u
  have r : (∑ j ∈ A, b * |(dipolar K).K i j|) ≤ b * normRow K := by
    rw [← mul_sum,← sum_row K i]
    exact mul_le_mul_of_nonneg_left (((dipolar K).finite i).sum_le_tsum A
      (fun j _ => abs_nonneg _)) w
  rw [total,total,← sum_sub_distrib]
  apply le_trans _ (add_le_add l r)
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  split_ifs with h
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg w (abs_nonneg _))
    unfold a
    linarith only [(finite temp K j x).2,(finite temp K j (Specification.flip i x)).1]
  · rw [zero_add]; exact far temp K h x

end Thermal.ExchangeTest
