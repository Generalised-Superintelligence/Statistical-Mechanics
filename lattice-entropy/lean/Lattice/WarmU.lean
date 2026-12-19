module

public import Lattice.WarmUMonomialRecurrence

/-!
# Exact monomial evaluation of the scalar two-point functional
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace Lattice.WarmU

def term (a b : ℝ) (n k : ℕ) : ℝ :=
  (k:ℝ)⁻¹*(a^k-b^k)*(a^(n-k)-b^(n-k))

def sumForm (a b : ℝ) (n : ℕ) : ℝ := -∑ k ∈ Finset.range n, term a b n k

theorem term_end (a b : ℝ) (n : ℕ) : term a b n n = 0 := by simp [term]

theorem term_zero (a b : ℝ) (n : ℕ) : term a b n 0 = 0 := by simp [term]

theorem term_recurrence (a b : ℝ) (n k : ℕ) (h : k ≤ n) :
    term a b (n+1) k-a*term a b n k =
      (a-b)*((k:ℝ)⁻¹*(a^k-b^k)*b^(n-k)) := by
  unfold term
  rw [show n+1-k = n-k+1 by omega,pow_succ,pow_succ]
  ring

theorem sum_recurrence (a b : ℝ) (n : ℕ) :
    sumForm a b (n+1)-a*sumForm a b n =
      -(a-b)*∑ j ∈ Finset.range n, ((j:ℝ)+1)⁻¹*(a^(j+1)-b^(j+1))*b^(n-1-j) := by
  have e : (∑ k ∈ Finset.range n, term a b n k) =
      ∑ k ∈ Finset.range (n+1), term a b n k := by
    rw [Finset.sum_range_succ,term_end,add_zero]
  unfold sumForm
  rw [e]
  calc
    _ = -(∑ k ∈ Finset.range (n+1), (term a b (n+1) k-a*term a b n k)) := by
      rw [Finset.sum_sub_distrib,← Finset.mul_sum]
      ring
    _ = -(∑ k ∈ Finset.range (n+1), (a-b)*((k:ℝ)⁻¹*(a^k-b^k)*b^(n-k))) := by
      congr 1
      refine Finset.sum_congr rfl fun k hk => term_recurrence a b n k
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    _ = _ := by
      rw [← Finset.mul_sum,← neg_mul,Finset.sum_range_succ']
      simp only [Nat.cast_zero,inv_zero,pow_zero,sub_self,zero_mul,add_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Nat.cast_add,Nat.cast_one]
      rw [show n-(j+1) = n-1-j by omega]

theorem monomial_sum (n : ℕ) (a b : ℝ) : U (fun x => x^n) a b = sumForm a b n := by
  induction n with
  | zero =>
    simpa [sumForm] using U_const 1 a b
  | succ n ih =>
    have h₁ := power_recurrence a b n
    have h₂ := sum_recurrence a b n
    rw [ih] at h₁
    exact sub_left_injective (h₁.trans h₂.symm)

/-- The scalar functional of a monomial has a finite divided-difference
formula. The empty sum covers degrees zero and one. -/
theorem monomial (n : ℕ) (a b : ℝ) :
    U (fun x => x^n) a b =
      -∑ k ∈ Finset.Ico 1 n, (k:ℝ)⁻¹*(a^k-b^k)*(a^(n-k)-b^(n-k)) := by
  rw [monomial_sum,sumForm]
  cases n with
  | zero => simp
  | succ n =>
    change -(∑ k ∈ Finset.range (n+1), term a b (n+1) k) =
      -(∑ k ∈ Finset.Ico 1 (n+1), term a b (n+1) k)
    rw [Finset.sum_Ico_eq_sub _ (Nat.succ_pos n),Finset.sum_range_one,term_zero,sub_zero]

end Lattice.WarmU
#print axioms Lattice.WarmU.monomial
