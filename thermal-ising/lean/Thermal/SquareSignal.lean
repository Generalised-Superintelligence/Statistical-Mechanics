module

public import Thermal.ExchangeBox

/-!
# The exchange observable on the square lattice

The inverse-power terms cancel when only the exchange changes. What
remains is exactly the four incident unit bonds with a factor of one
half. Single-site mismatch bounds control the expectation without any
independence hypothesis.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset
open Thermal.Cuts Thermal.Specification Thermal.Grid Thermal.Pure Thermal.WeakLimit
open Thermal.BlockSupport
namespace Thermal.SquareSignal

abbrev Plane := Site 2
abbrev State := Config Plane

def east : Plane := ![1,0]
def north : Plane := ![0,1]
def steps : Finset Plane := {east,-east,north,-north}

theorem four : steps.card = 4 := by decide

theorem rad_sq (z : Plane) : (rad z)^2 = (z 0:ℝ)^2 + (z 1:ℝ)^2 := by
  rw [rad,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp [xy,Real.norm_eq_abs]

private theorem unit_int (a b : ℤ) (hs : a^2 + b^2 = 1) :
    (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by
  have lo : -1 ≤ a := by nlinarith [sq_nonneg b]
  have hi : a ≤ 1 := by nlinarith [sq_nonneg b]
  have lo' : -1 ≤ b := by nlinarith [sq_nonneg a]
  have hi' : b ≤ 1 := by nlinarith [sq_nonneg a]
  interval_cases a <;> interval_cases b <;> norm_num at *

theorem unit_iff (z : Plane) : rad z = 1 ↔ z ∈ steps := by
  have formula : z ∈ steps ↔ (z 0 = 1 ∧ z 1 = 0) ∨ (z 0 = -1 ∧ z 1 = 0) ∨
      (z 0 = 0 ∧ z 1 = 1) ∨ (z 0 = 0 ∧ z 1 = -1) := by
    simp [steps,east,north,funext_iff,Fin.forall_fin_two]
  rw [formula]
  constructor
  · intro h
    have g := rad_sq z
    rw [h,one_pow] at g
    apply unit_int
    exact_mod_cast g.symm
  · intro h
    have r : (rad z)^2 = 1 := by
      rw [rad_sq]
      rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> norm_num [a,b]
    nlinarith [rad_nn z]

def signal (x : State) (i : Plane) := (∑ z ∈ steps, pair x i (i-z)) / 2

variable {s : ℝ} (hs : ((2:ℕ):ℝ) < s)

theorem gain_eq (J J' : ℝ) (i : Plane) (x : State) :
    rowGain (inversePower hs J) (inversePower hs J') i x = (J'-J) * signal x i := by
  unfold rowGain Specification.row signal
  rw [← (summable_bond _ x i).tsum_sub (summable_bond _ x i),
    ← (Equiv.subLeft i).tsum_eq,tsum_eq_sum (s := steps),← mul_div_assoc,Finset.mul_sum]
  · congr 1
    refine sum_congr rfl fun z hz => ?_
    simp only [bond,inversePower,physical,Equiv.subLeft_apply,sub_sub_cancel,
      (unit_iff z).mpr hz,ite_true,pair]
    ring
  · intro z hz
    simp [bond,inversePower,physical,(unit_iff z).not.mpr hz]

theorem pair_error (q x : State) (i j : Plane) :
    |pair x i j - pair q i j| ≤ 2 * (mismatch q i x + mismatch q j x) := by
  unfold mismatch pair sign
  cases x i <;> cases x j <;> cases q i <;> cases q j <;> norm_num

def bad (q : State) (i : Plane) (x : State) :=
  ∑ z ∈ steps, (mismatch q i x + mismatch q (i-z) x)

theorem signal_error (q x : State) (i : Plane) :
    |signal x i - signal q i| ≤ bad q i x := by
  unfold signal bad
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),
    div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm,Finset.mul_sum]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun z _ => pair_error q x i (i-z))

variable {μ : Law Plane} {ε : ℝ} {q : State}

theorem bad_integrable (q : State) (i : Plane) (μ : Law Plane) :
    Integrable (bad q i) (μ : Measure State) :=
  (continuous_finsetSum _ fun _ _ => (continuous_mismatch q i).add
    (continuous_mismatch q _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem expected_bad (pin : ∀ i, errorAt q i μ ≤ ε) (i : Plane) :
    (∫ x, bad q i x ∂(μ : Measure State)) ≤ 8 * ε := by
  have h (j : Plane) : Integrable (mismatch q j) (μ : Measure State) :=
    (continuous_mismatch q j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold bad
  rw [integral_finsetSum steps (f := fun z x => mismatch q i x + mismatch q (i-z) x)
    (fun z _ => (h i).add (h (i-z)))]
  calc
    _ ≤ ∑ _z ∈ steps, (ε + ε) := by
      refine sum_le_sum fun z _ => ?_
      rw [integral_add (h _) (h _)]
      exact add_le_add (pin i) (pin (i-z))
    _ = _ := by rw [sum_const,four,nsmul_eq_mul]; ring

theorem expected_gain (J J' : ℝ) (pin : ∀ i, errorAt q i μ ≤ ε) (i : Plane) :
    (J'-J) * signal q i - |J'-J| * (8 * ε) ≤
    ∫ x, rowGain (inversePower hs J) (inversePower hs J') i x ∂(μ : Measure State) := by
  have point (x : State) : (J'-J) * signal q i - |J'-J| * bad q i x ≤
      rowGain (inversePower hs J) (inversePower hs J') i x := by
    rw [gain_eq]
    have b := mul_le_mul_of_nonneg_left (signal_error q x i) (abs_nonneg (J'-J))
    rw [← abs_mul,abs_le] at b
    linarith only [b.1]
  have cint : Integrable (rowGain (inversePower hs J) (inversePower hs J') i)
      (μ : Measure State) :=
    (((continuous_row _ i).sub (continuous_row _ i)).div_const _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine le_trans ?_ (integral_mono
    ((integrable_const _).sub ((bad_integrable q i μ).const_mul _)) cint point)
  simp only [Pi.sub_apply,integral_sub (integrable_const _) ((bad_integrable q i μ).const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (expected_bad pin i) (abs_nonneg _)) _

end Thermal.SquareSignal
