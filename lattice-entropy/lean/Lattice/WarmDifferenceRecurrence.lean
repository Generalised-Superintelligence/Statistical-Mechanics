module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

noncomputable section
open scoped BigOperators Classical
open Polynomial

namespace Lattice.WarmDifference

variable {R : Type*} [Ring R] [Algebra ℝ R]

def tEval (A : R) (n : ℤ) : R := Polynomial.aeval A (Polynomial.Chebyshev.T ℝ n)

def uEval (A : R) (n : ℤ) : R := Polynomial.aeval A (Polynomial.Chebyshev.U ℝ n)

@[simp] theorem t_zero (A : R) : tEval A 0 = 1 := by simp [tEval]

@[simp] theorem t_one (A : R) : tEval A 1 = A := by simp [tEval]

@[simp] theorem u_zero (A : R) : uEval A 0 = 1 := by simp [uEval]

@[simp] theorem u_one (A : R) : uEval A 1 = 2 * A := by
  simp only [uEval, Polynomial.Chebyshev.U_one, map_mul, map_ofNat, aeval_X]

theorem t_rec (A : R) (n : ℤ) :
    tEval A (n + 2) = 2 * A * tEval A (n + 1) - tEval A n := by
  rw [tEval, Polynomial.Chebyshev.T_add_two]
  simp only [map_sub, map_mul, map_ofNat, aeval_X, tEval]

theorem u_rec (A : R) (n : ℤ) :
    uEval A (n + 2) = 2 * A * uEval A (n + 1) - uEval A n := by
  rw [uEval, Polynomial.Chebyshev.U_add_two]
  simp only [map_sub, map_mul, map_ofNat, aeval_X, uEval]

def delta (A B : R) (n : ℕ) : R := tEval A (n : ℤ) - tEval B (n : ℤ)

theorem delta_rec (A B : R) (n : ℕ) :
    delta A B (n+2) = 2 * A * delta A B (n+1) - delta A B n + 2 * (A-B) * tEval B ((n:ℤ)+1) := by
  unfold delta
  push_cast
  rw [t_rec, t_rec]
  noncomm_ring

def term (A B : R) (n j : ℕ) : R :=
  uEval A ((n : ℤ) - 1 - (j : ℤ)) * (A-B) * tEval B ((j:ℤ)+1)

def expansion (A B : R) (n : ℕ) : R :=
  uEval A (n : ℤ) * (A-B) + 2 * ∑ j ∈ Finset.range n, term A B n j

private theorem term_rec (A B : R) (n j : ℕ) :
    term A B (n + 2) j = 2*A*term A B (n+1) j - term A B n j := by
  unfold term
  push_cast
  have h := u_rec A ((n:ℤ)-1-(j:ℤ))
  have e1 : (n : ℤ) + 2 - 1 - j = (n : ℤ) - 1 - j + 2 := by ring
  have e2 : (n : ℤ) + 1 - 1 - j = (n : ℤ) - 1 - j + 1 := by ring
  rw [e1, e2, h]
  noncomm_ring

private theorem sum_rec (A B : R) (n : ℕ) :
    (∑ j ∈ Finset.range n, term A B (n+2) j) =
      2*A*(∑ j ∈ Finset.range n, term A B (n+1) j) - ∑ j ∈ Finset.range n, term A B n j := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ ↦ term_rec A B n j)

theorem expansion_rec (A B : R) (n : ℕ) :
    expansion A B (n+2) = 2*A*expansion A B (n+1) - expansion A B n + 2*(A-B)*tEval B ((n:ℤ)+2) := by
  unfold expansion
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, sum_rec]
  push_cast
  rw [u_rec]
  have h1 : term A B (n+2) n = (2*A)*(A-B)*tEval B ((n:ℤ)+1) := by
    unfold term
    push_cast
    rw [show (n : ℤ) + 2 - 1 - n = 1 by ring, u_one]
  have h2 : term A B (n+1) n = (A-B)*tEval B ((n:ℤ)+1) := by
    unfold term
    push_cast
    rw [show (n : ℤ) + 1 - 1 - n = 0 by ring, u_zero, one_mul]
  have h3 : term A B (n+2) (n+1) = (A-B)*tEval B ((n:ℤ)+2) := by
    unfold term
    push_cast
    rw [show (n : ℤ) + 2 - 1 - (n + 1) = 0 by ring, u_zero, one_mul]
    congr 1
  rw [h1,h2,h3]
  noncomm_ring

/-- Duhamel formula for the difference of Chebyshev polynomials of two
arbitrary, possibly noncommuting, operators. -/
theorem difference_formula (A B : R) (n : ℕ) :
    delta A B (n+1) = expansion A B n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [delta, expansion]
  | one =>
    have hA : tEval A 2 = 2*A*A-1 := by simpa using t_rec A 0
    have hB : tEval B 2 = 2*B*B-1 := by simpa using t_rec B 0
    simp [delta, expansion, term, hA, hB]
    noncomm_ring
  | more n ih ih' =>
    rw [show n+2+1 = n+1+2 by omega, delta_rec, expansion_rec, ih, ih']
    congr 1

end Lattice.WarmDifference
