module

public import Lattice.WarmDifferenceRecurrence
public import Continuum.ProductCost

@[expose] public section

noncomputable section
open scoped Classical BigOperators InnerProductSpace
open ContinuousLinearMap
open Continuum.RankBound (Cost)

namespace Lattice.WarmDifference

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev Op (H : Type u) [NormedAddCommGroup H] [NormedSpace ℂ H] := H →L[ℂ] H

theorem left_bound {A S : Op H} {M b : ℝ} (h : Cost A 1 M) (hb : 0 < b) (hs : ‖S‖ ≤ b) :
    Cost (S * A) 1 (b * M) := by
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hn : ‖(b : ℂ)⁻¹ • S‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb, inv_mul_eq_div,
      div_le_iff₀ hb, one_mul]
    exact hs
  have hc := Continuum.RankBound.scale (Continuum.ProductCost.left h hn) (b : ℂ)
  rw [← smul_comp, smul_smul, mul_inv_cancel₀ hb', one_smul] at hc
  change Cost (S ∘L A) 1 (b * M)
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb, Real.rpow_one] using hc

omit [CompleteSpace H] in
theorem cost_sum {ι : Type*} (s : Finset ι) (f : ι → Op H) (m : ι → ℝ)
    (h : ∀ i ∈ s, Cost (f i) 1 (m i)) : Cost (∑ i ∈ s, f i) 1 (∑ i ∈ s, m i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Continuum.ProductCost.zero : Cost (0 : Op H) 1 0)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact Continuum.RankBound.add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem sum_reverse (n : ℕ) : (∑ j ∈ Finset.range n, ((n : ℝ) - (j : ℝ))) =
    (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h : (∑ j ∈ Finset.range n, (((n+1:ℕ):ℝ) - (j : ℝ))) =
        (∑ j ∈ Finset.range n, ((n : ℝ) - (j : ℝ))) + (n : ℝ) := by
      calc
        _ = ∑ j ∈ Finset.range n, (((n:ℝ)-(j:ℝ))+1) := by
          apply Finset.sum_congr rfl
          intro j _
          push_cast
          ring
        _ = _ := by rw [Finset.sum_add_distrib]; simp
    rw [h, ih]
    push_cast
    ring

theorem term_cost {A B : Op H} {M : ℝ} (h : Cost (A-B) 1 M)
    (hU : ∀ n : ℕ, ‖uEval A (n:ℤ)‖ ≤ (n:ℝ)+1)
    (hT : ∀ n : ℕ, ‖tEval B (n:ℤ)‖ ≤ 1) (n j : ℕ) (hj : j < n) :
    Cost (term A B n j) 1 (((n:ℝ)-(j:ℝ))*M) := by
  have hr : (j : ℝ) < (n : ℝ) := by exact_mod_cast hj
  have hUb : ‖uEval A ((n:ℤ)-1-j)‖ ≤ (n:ℝ)-(j:ℝ) := by
    rw [show (n:ℤ)-1-j = ↑(n-1-j : ℕ) by omega]
    refine (hU (n-1-j)).trans_eq ?_
    rw [Nat.cast_sub (show j ≤ n-1 by omega), Nat.cast_sub (show 1 ≤ n by omega)]
    push_cast
    ring
  have hleft := left_bound h (sub_pos.mpr hr) hUb
  have hTb : ‖tEval B ((j:ℤ)+1)‖ ≤ 1 := by exact_mod_cast hT (j+1)
  exact Continuum.ProductCost.right hleft hTb

/-- Quadratic difference bound for Chebyshev polynomials. The proof uses
only the uniform bounds of the first and second kind evaluations. -/
theorem difference_cost_general {A B : Op H} {M : ℝ} (h : Cost (A-B) 1 M)
    (hU : ∀ n : ℕ, ‖uEval A (n:ℤ)‖ ≤ (n:ℝ)+1)
    (hT : ∀ n : ℕ, ‖tEval B (n:ℤ)‖ ≤ 1) (n : ℕ) :
    Cost (delta A B n) 1 ((n:ℝ)^2*M) := by
  cases n with
  | zero => simpa [delta] using (Continuum.ProductCost.zero : Cost (0 : Op H) 1 0)
  | succ n =>
    rw [difference_formula]
    have hfirst := left_bound h (by positivity : 0 < (n:ℝ)+1) (hU n)
    have hsum := cost_sum (Finset.range n) (term A B n) (fun j ↦ ((n:ℝ)-(j:ℝ))*M)
      (fun j hj ↦ term_cost h hU hT n j (Finset.mem_range.mp hj))
    have h2 := Continuum.RankBound.scale hsum (2:ℂ)
    have htwo : (2:ℂ) • (∑ j ∈ Finset.range n, term A B n j) = 2 * (∑ j ∈ Finset.range n, term A B n j) := by
      rw [two_smul, two_mul]
    rw [htwo] at h2
    have htotal := Continuum.RankBound.add hfirst h2
    refine Continuum.RankBound.mono htotal ?_
    rw [← Finset.sum_mul, sum_reverse, Real.rpow_one]
    norm_num
    ring_nf
    exact le_rfl

end Lattice.WarmDifference
