module

public import Thermal.CodedPressure

/-!
# Stability of finite-volume scores under an exchange shift

Changing the exterior costs a boundary term. The bulk term has the
same Lipschitz constant as the two bonds per site. All constants are
independent of the boundary data and the shape of the volume.
-/

@[expose] public section
noncomputable section
open Finset Thermal.Specification Thermal.BlockSupport Thermal.WeakLimit
open Thermal.SquareSignal

namespace Thermal.ExchangeError

def boundary (J K : ℝ) (A : Finset Plane) :=
  3 * (leak (dipolar J) A + leak (dipolar K) A)

def expense (J K : ℝ) (A : Finset Plane) :=
  boundary J K A + 4 * |K-J| * A.card

theorem two (x : State) (i : Plane) : |signal x i| ≤ 2 := by
  have a (z : Plane) : |Cuts.pair x i (i-z)| = 1 := by
    unfold Cuts.pair Cuts.sign
    split_ifs <;> norm_num
  rw [signal,abs_div]
  apply (div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (abs_nonneg _)).trans
  simp only [a,sum_const,four]
  norm_num

theorem gain_lower (J K : ℝ) (A : Finset Plane) (x : State) :
    -(2 * |K-J| * A.card) ≤ gain (dipolar J) (dipolar K) A x +
      (leak (dipolar J) A + leak (dipolar K) A) / 2 := by
  apply le_trans _ (row_gain_bound (dipolar J) (dipolar K) A x)
  have e : -(2 * |K-J| * A.card) = ∑ _i ∈ A, -(2 * |K-J|) := by
    rw [sum_const,nsmul_eq_mul]; ring
  rw [e]
  apply sum_le_sum
  intro i _
  have r : rowGain (dipolar J) (dipolar K) i x = (K-J) * signal x i :=
    gain_eq (s := 3) (by norm_num) J K i x
  rw [r]
  apply (abs_le.mp _).1
  rw [abs_mul,mul_comm 2]
  exact mul_le_mul_of_nonneg_left (two x i) (abs_nonneg _)

theorem score (J K : ℝ) (A : Finset Plane) (q b : State) (x : Config A) :
    pinnedScore (dipolar J) A q x - pinnedScore (dipolar K) A b x ≤ expense J K A / 2 := by
  have l := gain_lower J K A (patch A q x)
  have r := (abs_le.mp (inside_error (dipolar J) A (patch A q x))).2
  have s := (abs_le.mp (inside_error (dipolar K) A (patch A b x))).1
  simp only [gain,inside_patch] at l r s
  unfold pinnedScore expense boundary
  linarith only [l,r,s]

theorem score_difference (J K : ℝ) (A : Finset Plane) (q b : State) (x y : Config A) :
    pinnedScore (dipolar J) A q x - pinnedScore (dipolar J) A q y ≤
    expense J K A + pinnedScore (dipolar K) A b x - pinnedScore (dipolar K) A b y := by
  have a := score J K A q b x
  have c := score K J A b q y
  have w : expense K J A = expense J K A := by
    unfold expense boundary
    rw [abs_sub_comm J K,add_comm (leak (dipolar K) A)]
  rw [w] at c
  linarith

end Thermal.ExchangeError
