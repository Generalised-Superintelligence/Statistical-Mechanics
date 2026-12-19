module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Lattice.WarmSpitzer

open Finset
open scoped BigOperators

noncomputable def value {n : ℕ} (x : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i < n then x ⟨i,h⟩ else 0

noncomputable def prefixSum {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, value x i

theorem prefix_eq {n k : ℕ} (x : Fin n → ℝ) (hk : k ≤ n) :
    prefixSum x k = ∑ i : Fin n, if i.val < k then x i else 0 := by
  have e : ∀ i : Fin n, (if i.val < k then x i else 0) =
      (if i.val < k then value x i.val else 0) := by
    intro i
    simp [value, i.isLt]
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then value x i else 0), ← sum_filter]
  unfold prefixSum
  congr 1
  ext i
  simp
  omega

@[simp] theorem prefix_zero {n : ℕ} (x : Fin n → ℝ) : prefixSum x 0 = 0 := by
  simp [prefixSum]

theorem prefix_succ {n : ℕ} (x : Fin n → ℝ) (j : ℕ) :
    prefixSum x (j+1) = prefixSum x j + value x j := by
  simp [prefixSum, sum_range_succ]

noncomputable def peak {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  (range (k+1)).sup' (by simp) (prefixSum x)

theorem prefix_le_peak {n : ℕ} (x : Fin n → ℝ) {j k : ℕ} (hjk : j ≤ k) :
    prefixSum x j ≤ peak x k :=
  le_sup' (prefixSum x) (by simp; omega)

theorem peak_attained {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :
    ∃ j ≤ k, peak x k = prefixSum x j := by
  obtain ⟨j, hj, he⟩ := exists_mem_eq_sup' (by simp : (range (k+1)).Nonempty) (prefixSum x)
  exact ⟨j, by simpa using hj, he⟩

@[simp] theorem peak_zero {n : ℕ} (x : Fin n → ℝ) : peak x 0 = 0 := by
  simp [peak, range_one]

theorem peak_nonneg {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : 0 ≤ peak x k := by
  simpa using prefix_le_peak x (Nat.zero_le k)

theorem peak_succ {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :
    peak x (k+1) = max (peak x k) (prefixSum x (k+1)) := by
  apply le_antisymm
  · obtain ⟨j, hj, h⟩ := peak_attained x (k+1)
    rw [h]
    by_cases hj' : j ≤ k
    · exact (prefix_le_peak x hj').trans (le_max_left ..)
    · have : j = k+1 := by omega
      rw [this]
      exact le_max_right ..
  · apply max_le
    · obtain ⟨j, hj, h⟩ := peak_attained x k
      rw [h]
      exact prefix_le_peak x (by omega)
    · exact prefix_le_peak x le_rfl

def forward (k i : ℕ) : ℕ :=
  if i+1 < k then i+1 else if i+1 = k then 0 else i

def backward (k i : ℕ) : ℕ :=
  if i = 0 then k-1 else if i < k then i-1 else i

/-- Rotate the first k entries one place to the left. -/
def rotate {n : ℕ} (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) : Equiv.Perm (Fin n) where
  toFun i := ⟨forward k i.val, by unfold forward; split_ifs <;> omega⟩
  invFun i := ⟨backward k i.val, by unfold backward; split_ifs <;> omega⟩
  left_inv := by
    intro i
    apply Fin.ext
    change backward k (forward k i.val) = i.val
    by_cases hi : i.val+1 < k
    · simp [forward, backward, hi]
    · by_cases he : i.val+1 = k
      · simp [forward, backward, he]
        omega
      · simp [forward, backward, hi, he, show i.val ≠ 0 by omega,
          show ¬i.val < k by omega]
  right_inv := by
    intro i
    apply Fin.ext
    change forward k (backward k i.val) = i.val
    unfold backward forward
    split_ifs <;> omega

theorem value_rotate_lt {n k i : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (x : Fin n → ℝ) (hi : i+1 < k) :
    value (x ∘ rotate k hk hkn) i = value x (i+1) := by
  simp [value, show i < n by omega, show i+1 < n by omega,
    Function.comp_apply, rotate, forward, hi]

theorem value_rotate_last {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (x : Fin n → ℝ) :
    value (x ∘ rotate k hk hkn) (k-1) = value x 0 := by
  simp [value, show k-1 < n by omega, show 0 < n by omega,
    Function.comp_apply, rotate, forward,
    show k-1+1 = k by omega]

theorem prefix_rotate_lt {n k j : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (x : Fin n → ℝ) (hj : j < k) :
    prefixSum (x ∘ rotate k hk hkn) j = prefixSum x (j+1) - value x 0 := by
  unfold prefixSum
  rw [sum_range_succ']
  have e : (∑ i ∈ range j, value (x ∘ rotate k hk hkn) i) =
      ∑ i ∈ range j, value x (i+1) := by
    apply sum_congr rfl
    intro i hi
    apply value_rotate_lt
    simp only [mem_range] at hi
    omega
  rw [e]
  ring

theorem prefix_rotate_total {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (x : Fin n → ℝ) :
    prefixSum (x ∘ rotate k hk hkn) k = prefixSum x k := by
  have h := prefix_succ (x ∘ rotate k hk hkn) (k-1)
  rw [prefix_rotate_lt (j := k-1) hk hkn x (by omega), value_rotate_last,
    show k-1+1 = k by omega] at h
  linarith

/-- If the total is positive, removing the first increment identifies the
preceding peak of the rotated word with the original peak minus that increment. -/
theorem peak_rotate {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (x : Fin n → ℝ) (ht : 0 < prefixSum x k) :
    peak (x ∘ rotate k hk hkn) (k-1) = peak x k - value x 0 := by
  apply le_antisymm
  · obtain ⟨j, hj, he⟩ := peak_attained (x ∘ rotate k hk hkn) (k-1)
    rw [he, prefix_rotate_lt hk hkn x (by omega)]
    exact sub_le_sub_right (prefix_le_peak x (by omega)) _
  · obtain ⟨j, hj, he⟩ := peak_attained x k
    have hj₀ : j ≠ 0 := by
      intro hj₀
      rw [hj₀, prefix_zero] at he
      have hh := prefix_le_peak x (le_refl k)
      linarith
    have hh := prefix_le_peak (x ∘ rotate k hk hkn) (show j-1 ≤ k-1 by omega)
    rw [prefix_rotate_lt hk hkn x (by omega), show j-1+1 = j by omega] at hh
    rwa [he]

end Lattice.WarmSpitzer
