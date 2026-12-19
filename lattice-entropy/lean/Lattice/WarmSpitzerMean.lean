module

public import Lattice.WarmSpitzer

@[expose] public section

namespace Lattice.WarmSpitzer

open Finset
open scoped BigOperators

theorem sum_rotate {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (x : Fin n → ℝ) (F : (Fin n → ℝ) → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), F ((x ∘ σ) ∘ rotate k hk hkn)) =
      ∑ σ : Equiv.Perm (Fin n), F (x ∘ σ) := by
  classical
  exact Equiv.sum_comp (Equiv.mulRight (rotate k hk hkn))
    (fun σ : Equiv.Perm (Fin n) => F (x ∘ σ))

/-- Symmetry of each entry within the rotated segment, with any weight
depending only on the sum of the segment. -/
noncomputable def weightedSum {n : ℕ} (x : Fin n → ℝ) (k : ℕ) (w : ℝ → ℝ) (i : ℕ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), w (prefixSum (x ∘ σ) k) * value (x ∘ σ) i

theorem weightedSum_adjacent {n k i : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (x : Fin n → ℝ) (w : ℝ → ℝ) (hi : i+1 < k) :
    weightedSum x k w i = weightedSum x k w (i+1) := by
  classical
  unfold weightedSum
  rw [← sum_rotate hk hkn x (fun y => w (prefixSum y k) * value y i)]
  apply sum_congr rfl
  intro σ _
  rw [prefix_rotate_total, value_rotate_lt hk hkn (x ∘ σ) hi]

theorem weightedSum_constant {n k i : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (x : Fin n → ℝ) (w : ℝ → ℝ) (hi : i < k) :
    weightedSum x k w i = weightedSum x k w 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← weightedSum_adjacent hk hkn x w hi]
    exact ih (by omega)

theorem weightedSum_total {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (x : Fin n → ℝ) (w : ℝ → ℝ) :
    (k : ℝ) * weightedSum x k w 0 =
      ∑ σ : Equiv.Perm (Fin n), w (prefixSum (x ∘ σ) k) * prefixSum (x ∘ σ) k := by
  classical
  have h : (∑ i ∈ range k, weightedSum x k w i) = (k : ℝ) * weightedSum x k w 0 := by
    calc
      _ = ∑ i ∈ range k, weightedSum x k w 0 := by
        apply sum_congr rfl
        intro i hi
        exact weightedSum_constant hk hkn x w (mem_range.mp hi)
      _ = _ := by simp [nsmul_eq_mul]
  rw [← h]
  unfold weightedSum
  rw [sum_comm]
  simp_rw [← mul_sum]
  rfl

noncomputable def increase {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  peak x k - peak x (k-1)

noncomputable def positiveWeight (t : ℝ) : ℝ := if 0 < t then 1 else 0

noncomputable def paidPeak {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  positiveWeight (prefixSum x k) * peak x k

theorem increase_zero {n k : ℕ} (hk : 0 < k) (x : Fin n → ℝ)
    (h : prefixSum x k ≤ 0) : increase x k = 0 := by
  have hstep := peak_succ x (k-1)
  rw [show k-1+1 = k by omega] at hstep
  unfold increase
  rw [hstep, max_eq_left (h.trans (peak_nonneg _ _)), sub_self]

theorem increase_rotate {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (x : Fin n → ℝ) :
    increase (x ∘ rotate k hk hkn) k =
      paidPeak (x ∘ rotate k hk hkn) k - paidPeak x k +
      positiveWeight (prefixSum x k) * value x 0 := by
  by_cases hp : 0 < prefixSum x k
  · unfold increase paidPeak positiveWeight
    rw [prefix_rotate_total, ite_eq_left hp, peak_rotate hk hkn x hp]
    ring
  · have ht : prefixSum (x ∘ rotate k hk hkn) k ≤ 0 := by
      rw [prefix_rotate_total]
      exact le_of_not_gt hp
    rw [increase_zero hk _ ht]
    unfold paidPeak positiveWeight
    simp [prefix_rotate_total, hp]

theorem sum_increase {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (x : Fin n → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), increase (x ∘ σ) k) =
      (k : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), max 0 (prefixSum (x ∘ σ) k) := by
  classical
  have h : (∑ σ : Equiv.Perm (Fin n), increase (x ∘ σ) k) =
      weightedSum x k positiveWeight 0 := by
    calc
      _ = ∑ σ : Equiv.Perm (Fin n), increase ((x ∘ σ) ∘ rotate k hk hkn) k :=
        (sum_rotate hk hkn x (fun y => increase y k)).symm
      _ = ∑ σ : Equiv.Perm (Fin n),
          (paidPeak ((x ∘ σ) ∘ rotate k hk hkn) k - paidPeak (x ∘ σ) k +
            positiveWeight (prefixSum (x ∘ σ) k) * value (x ∘ σ) 0) := by
        apply sum_congr rfl
        intro σ _
        exact increase_rotate hk hkn (x ∘ σ)
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib,
          sum_rotate hk hkn x (fun y => paidPeak y k), sub_self, zero_add]
        rfl
  rw [h]
  have ht := weightedSum_total hk hkn x positiveWeight
  have he (t : ℝ) : positiveWeight t * t = max 0 t := by
    by_cases h : 0 < t
    · simp [positiveWeight, h, max_eq_right h.le]
    · simp [positiveWeight, h, max_eq_left (le_of_not_gt h)]
  simp_rw [he] at ht
  field_simp [show (k : ℝ) ≠ 0 by positivity]
  linarith

/-- First moment Spitzer identity for all permutations with equal weights.
The peak includes the initial zero and the total final sum. -/
theorem permutation_identity {n : ℕ} (x : Fin n → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), peak (x ∘ σ) n) =
      ∑ k ∈ Icc 1 n, (k : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), max 0 (prefixSum (x ∘ σ) k) := by
  classical
  calc
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ j ∈ range n,
        (peak (x ∘ σ) (j+1) - peak (x ∘ σ) j) := by
      apply sum_congr rfl
      intro σ _
      rw [sum_range_sub, peak_zero, sub_zero]
    _ = ∑ j ∈ range n, ∑ σ : Equiv.Perm (Fin n), increase (x ∘ σ) (j+1) := by
      rw [sum_comm]
      simp [increase]
    _ = ∑ j ∈ range n, ((j+1 : ℕ) : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), max 0 (prefixSum (x ∘ σ) (j+1)) := by
      apply sum_congr rfl
      intro j hj
      exact sum_increase (by omega) (by simpa using hj) x
    _ = _ := by
      have h : Icc 1 n = Ico 1 (n+1) := by
        ext i
        simp only [mem_Icc, mem_Ico]
        omega
      rw [h, sum_Ico_eq_sum_range]
      simp [add_comm]

theorem prefix_total_perm {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    prefixSum (x ∘ σ) n = ∑ i, x i := by
  rw [prefix_eq _ le_rfl]
  simp only [Fin.isLt, ite_eq_left, Function.comp_apply]
  exact Equiv.sum_comp σ x

/-- Every partial sum of a closed walk has mean zero under permutation. -/
theorem sum_closed_prefix {n k : ℕ} (x : Fin n → ℝ) (hk : k ≤ n)
    (hx : ∑ i, x i = 0) :
    (∑ σ : Equiv.Perm (Fin n), prefixSum (x ∘ σ) k) = 0 := by
  by_cases hn : 0 < n
  · have hs : weightedSum x n (fun _ => 1) 0 = 0 := by
      have ht := weightedSum_total hn (le_refl n) x (fun _ => 1)
      simp [prefix_total_perm, hx] at ht
      exact ht.resolve_left (by omega)
    have he : (∑ σ : Equiv.Perm (Fin n), prefixSum (x ∘ σ) k) =
        ∑ i ∈ range k, weightedSum x n (fun _ => 1) i := by
      unfold prefixSum weightedSum
      rw [sum_comm]
      simp
    rw [he]
    apply sum_eq_zero
    intro i hi
    rw [weightedSum_constant hn le_rfl x _ (lt_of_lt_of_le (mem_range.mp hi) hk), hs]
  · have : k = 0 := by omega
    simp [this]

theorem sum_positive_closed {n k : ℕ} (x : Fin n → ℝ) (hk : k ≤ n)
    (hx : ∑ i, x i = 0) :
    (∑ σ : Equiv.Perm (Fin n), max 0 (prefixSum (x ∘ σ) k)) =
      (∑ σ : Equiv.Perm (Fin n), |prefixSum (x ∘ σ) k|) / 2 := by
  have e (t : ℝ) : max 0 t = (t + |t|) / 2 := by
    by_cases ht : 0 ≤ t
    · rw [max_eq_right ht, abs_of_nonneg ht]
      ring
    · rw [max_eq_left (le_of_not_ge ht), abs_of_nonpos (le_of_not_ge ht)]
      ring
  simp_rw [e]
  rw [← sum_div, sum_add_distrib, sum_closed_prefix x hk hx, zero_add]

/-- Closed walks eliminate the last step and replace the positive part
of each partial sum with half its modulus. -/
theorem closed_walk {n : ℕ} (x : Fin n → ℝ) (hx : ∑ i, x i = 0) :
    (∑ σ : Equiv.Perm (Fin n), peak (x ∘ σ) n) =
      ∑ k ∈ Ico 1 n, (k : ℝ)⁻¹ *
        (∑ σ : Equiv.Perm (Fin n), |prefixSum (x ∘ σ) k|) / 2 := by
  rw [permutation_identity]
  calc
    _ = ∑ k ∈ Ico 1 n, (k : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), max 0 (prefixSum (x ∘ σ) k) := by
      symm
      apply sum_subset
      · intro k hk
        simp only [mem_Ico] at hk
        exact mem_Icc.mpr ⟨hk.1, hk.2.le⟩
      · intro k hk hkn
        have he : k = n := by
          simp only [mem_Icc, mem_Ico] at hk hkn
          omega
        simp [he, prefix_total_perm, hx]
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      rw [sum_positive_closed x ((mem_Ico.mp hk).2.le) hx]
      ring

end Lattice.WarmSpitzer
