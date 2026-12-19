module

public import Dipolar.AxialBand

/-!
# The central coefficient of a finite Jacobi product

A ratio identity gives the normalization exactly. Its lower
bound is a product of even factors, which can be truncated at
a different length from the odd factors of the angular part.
-/

@[expose] public section
noncomputable section
open Real Filter Topology
open Dipolar.GaussianProduct Dipolar.GaussianTheta Dipolar.AngularProduct
open scoped Classical
namespace Dipolar.CentralProduct

def evenPart (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (1-q * factor q n) * evenPart q n

variable {q : ℝ}

theorem between (p : 0 < q) (u : q < 1) (n : ℕ) :
    0 < 1-q * factor q n ∧ 1-q * factor q n ≤ 1 :=
  ⟨sub_pos.mpr ((mul_le_of_le_one_right p.le (factor_lt p u n).le).trans_lt u),
    sub_le_self _ (mul_pos p (factor_pos p _)).le⟩

theorem pos (p : 0 < q) (u : q < 1) (n : ℕ) : 0 < evenPart q n := by
  induction n with
  | zero => simp [evenPart]
  | succ n h => exact mul_pos (between p u n).1 h

theorem antitone (p : 0 < q) (u : q < 1) : Antitone (evenPart q) := by
  apply antitone_nat_of_succ_le
  intro n
  exact mul_le_of_le_one_left (pos p u n).le (between p u n).2

theorem recursion (p : 0 < q) (n : ℕ) :
    coeff q (n+1) 0 * (1-q*factor q n) =
      (1-factor q n ^ 2) * (1+q*factor q n) * coeff q n 0 := by
  have a := adjacent p n 0
  simp only [ratio,zpow_zero,mul_one,zero_add] at a
  rw [coeff,zero_sub,even,zero_add]
  linear_combination 2 * factor q n * a

theorem exact_product (p : 0 < q) (n : ℕ) :
    coeff q n 0 * evenPart q n ^ 2 = evenPart q (2*n) := by
  induction n with
  | zero => simp [coeff,evenPart]
  | succ n h =>
    have k : q * factor q (2*n) = factor q n ^ 2 := by
      rw [factor,factor,mul_comm 2 n,pow_mul]
      ring
    rw [evenPart,Nat.mul_succ,evenPart,evenPart,factor_succ,← h]
    rw [show q*(q^2 * factor q (2*n)) = (q * factor q n)^2 by
      linear_combination q^2 * k,k]
    linear_combination (1-q*factor q n) * evenPart q n ^ 2 * recursion p n

theorem control (p : 0 < q) (u : q < 1) {m n : ℕ} (h : m ≤ n) :
    coeff q m 0 * evenPart q n ≤ 1 := by
  refine (mul_le_mul_of_nonneg_left (antitone p u h) (central p m).le).trans ?_
  apply le_of_mul_le_mul_right _ (pos p u m)
  rw [mul_assoc,← sq,exact_product p,one_mul]
  exact antitone p u (by omega)

end Dipolar.CentralProduct
