module

public import Lattice.PatternCostCore

/-! A label perturbation changes a level statistic on at most the
integer thresholds lying between the two labels. -/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped Classical
namespace Lattice.Pattern

variable {G : Type*}

def changed (c c' : G → ℤ) (a : G) (n : ℤ) : ℝ :=
  if n ∈ Finset.Ico (min (c a) (c' a)) (max (c a) (c' a)) then 1 else 0

theorem changed_nonneg (c c' : G → ℤ) (a : G) (n : ℤ) :
    0 ≤ changed c c' a n := by unfold changed; split <;> norm_num

theorem changed_sum (c c' : G → ℤ) (a : G) :
    HasSum (changed c c' a) (|(c a:ℝ)-(c' a:ℝ)|) := by
  have h := indicator_sum (Finset.Ico (min (c a) (c' a)) (max (c a) (c' a))) 1
  rw [mul_one,Int.card_Ico] at h
  have hnn : 0 ≤ max (c a) (c' a)-min (c a) (c' a) := by omega
  have hc : ((max (c a) (c' a)-min (c a) (c' a)).toNat:ℝ) =
      ((max (c a) (c' a)-min (c a) (c' a):ℤ):ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnn
  rw [hc,Int.cast_sub,Int.cast_max,Int.cast_min,max_sub_min_eq_abs,abs_sub_comm] at h
  exact h

theorem row_lipschitz (q : Finset G → ℝ) (B : Finset G) (c c' : G → ℤ)
    {M : ℝ} (hM : 0 ≤ M) (bound : ∀ S, S ⊆ B → |q S| ≤ M) (n : ℤ) :
    |row q B c n-row q B c' n| ≤ 2*M*(∑ a ∈ B, changed c c' a n) := by
  let S := B.filter (fun a => n < c a)
  let S' := B.filter (fun a => n < c' a)
  have hrow : row q B c n-row q B c' n = q S-q S' := by
    unfold row S S'
    ring
  rw [hrow]
  by_cases e : S = S'
  · rw [e,sub_self,abs_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => changed_nonneg c c' a n)
  · have hne : ∃ a ∈ B, n ∈ Finset.Ico (min (c a) (c' a)) (max (c a) (c' a)) := by
      by_contra h
      push Not at h
      apply e
      exact Finset.filter_congr fun a ha => by
        have ha' := h a ha
        rw [Finset.mem_Ico] at ha'
        omega
    obtain ⟨a,ha,h⟩ := hne
    have hs : 1 ≤ ∑ a ∈ B, changed c c' a n := by
      have hv := Finset.single_le_sum (fun a _ => changed_nonneg c c' a n) ha
      rwa [show changed c c' a n = 1 by simp [changed,h]] at hv
    have hS := bound S (Finset.filter_subset _ _)
    have hS' := bound S' (Finset.filter_subset _ _)
    calc
      |q S-q S'| ≤ |q S|+|q S'| := abs_sub _ _
      _ ≤ 2*M := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hs

/-- The level extension is Lipschitz in the sum of integer label
displacements. The Lipschitz constant uses only the uniform bound
on the original finite statistic. -/
theorem cost_lipschitz (q : Finset G → ℝ) (q0 : q ∅ = 0) (B : Finset G)
    (c c' : G → ℤ) {M : ℝ} (hM : 0 ≤ M)
    (bound : ∀ S, S ⊆ B → |q S| ≤ M) :
    |cost q B c-cost q B c'| ≤ 2*M*∑ a ∈ B, |(c a:ℝ)-(c' a:ℝ)| := by
  have hc := row_summable q q0 B c
  have hc' := row_summable q q0 B c'
  have hsum : HasSum (fun n : ℤ => 2*M*∑ a ∈ B, changed c c' a n)
      (2*M*∑ a ∈ B, |(c a:ℝ)-(c' a:ℝ)|) :=
    (hasSum_sum (s := B) (fun a _ => changed_sum c c' a)).mul_left _
  unfold cost
  rw [← hc.tsum_sub hc']
  calc
    _ ≤ ∑' n : ℤ, |row q B c n-row q B c' n| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hc.sub hc').norm
    _ ≤ ∑' n : ℤ, 2*M*∑ a ∈ B, changed c c' a n :=
      (hc.sub hc').abs.tsum_le_tsum (row_lipschitz q B c c' hM bound)
        hsum.summable
    _ = _ := hsum.tsum_eq

#print axioms cost_lipschitz

end Lattice.Pattern
