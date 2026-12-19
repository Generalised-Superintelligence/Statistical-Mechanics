module

public import Dipolar.SideGap

/-!
# Isolation of the shortest square among all rectangles
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.RectangleSplit Dipolar.ReversalEnergy
open Dipolar.StrongPlaquette Dipolar.OpenHamiltonian Dipolar.IntervalPairs
open Dipolar.SideGap (short positive minimum)
open Dipolar.CheckerSelection (cost single)
namespace Dipolar.RectangleGap

def span : Finset ℤ := {-1,0,1}
def gap := min (side 2) (side 1 - 4*side 2)

theorem pos : 0 < gap := lt_min positive (sub_pos.mpr short)

theorem outside {k : ℤ} (h : k ∉ span) : pairs 2 k = 0 := by
  have e : overlap 2 k = 0 := by
    simp only [span,mem_insert,mem_singleton] at h
    unfold overlap
    omega
  rw [pairs,e,Nat.cast_zero,zero_mul]

theorem expand (f : ℤ → ℝ) : ∑ i ∈ span, f i = f (-1) + (f 0 + f 1) := by
  simp [span]

set_option maxHeartbeats 1200000 in
theorem internal_two : internal 2 2 = -8*(1-c₁) + √2 := by
  unfold internal
  rw [tsum_eq_sum (s := span ×ˢ span) (by
    intro a h
    rw [mem_product] at h
    by_cases b : a.1 ∈ span
    · rw [outside (show a.2 ∉ span from fun l => h ⟨b,l⟩),mul_zero,mul_zero]
    · rw [outside b,zero_mul,mul_zero]),sum_product]
  simp only [expand]
  have a : pairs 2 0 = 2 := by norm_num [pairs,overlap,SpectralGap.sign_zero]
  have b : pairs 2 1 = -1 := by norm_num [pairs,overlap,SpectralGap.sign_one]
  have c : pairs 2 (-1) = -1 := by simpa only [pairs,overlap,SpectralGap.sign_neg,
    Int.natAbs_neg] using b
  have r := GaussianMoment.value (by norm_num : (0:ℝ) < 2)
  norm_num [a,b,c,OpenHamiltonian.formula,radiusSq,r,Real.zero_rpow (by norm_num : -(3/2:ℝ) ≠ 0)]
  ring

theorem square : amount 2 2 = cost := by
  rw [amount,internal_two]
  unfold c₁ cost
  push_cast
  ring

theorem sides {m n : ℕ} (u : 0 < m) (v : 0 < n) (e : ¬(m = 2 ∧ n = 2)) :
    4 * side 2 + gap ≤ n * side m + m * side n := by
  have a := min_le_left (side 2) (side 1-4*side 2)
  have b := min_le_right (side 2) (side 1-4*side 2)
  have t : 0 < side 1 := by linarith only [positive,short]
  have r : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from u)
  have s : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from v)
  unfold gap
  have p (k : ℕ) (h : 0 < k) : 0 ≤ side k := by
    by_cases q : k = 1
    · exact q ▸ t.le
    exact positive.le.trans (minimum (by omega))
  by_cases h : m = 1
  · subst m
    push_cast
    linarith only [b,p _ v,mul_le_mul_of_nonneg_right s t.le]
  by_cases l : n = 1
  · subst n
    push_cast
    linarith only [b,p _ u,mul_le_mul_of_nonneg_right r t.le]
  have w : (5:ℝ) ≤ (m:ℝ) + n := by exact_mod_cast (show 5 ≤ m+n by omega)
  have q := mul_le_mul_of_nonneg_left (minimum (m := m) (by omega)) (Nat.cast_nonneg (α:=ℝ) n)
  have z := mul_le_mul_of_nonneg_left (minimum (m := n) (by omega)) (Nat.cast_nonneg (α:=ℝ) m)
  linarith only [a,q,z,mul_le_mul_of_nonneg_right w positive.le]

theorem isolated {m n : ℕ} (u : 0 < m) (v : 0 < n) (e : ¬(m = 2 ∧ n = 2)) :
    cost + gap ≤ amount m n := by
  rw [← square,RectangleSplit.split,RectangleSplit.split]
  push_cast
  linarith only [sides u v e,CornerIntegral.minimum u v]

end Dipolar.RectangleGap
