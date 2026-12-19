module

public import Dipolar.ReferenceReduction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# A geometric majorant for the cosine tails

The j-th term starts at degree j+1 in squared frequency. The extra
factor j+1 allows a mixed difference to be bounded without losing
the two frequency factors at either axis.
-/

@[expose] public section
noncomputable section
open Finset

namespace Dipolar.SeriesTail

def eps : ℝ := 1/10000000
def fact (j : ℕ) : ℝ := (Nat.factorial (2*(j+1)) : ℝ)
def env (R : ℝ) (j : ℕ) := ((j:ℝ)+1)*R^j/fact j

variable {R C v : ℝ} {m j : ℕ}

theorem positive (j : ℕ) : 0 < fact j := by unfold fact;positivity

theorem step (j : ℕ) :
    fact (j+1) = (2*(j:ℝ)+4)*(2*j+3)*fact j := by
  unfold fact
  rw [show 2*(j+1+1)=2*(j+1)+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  ring

theorem shrink (r : 0 ≤ R) (d : 4*R ≤ (2*(j:ℝ)+4)*(2*j+3)) :
    env R (j+1) ≤ env R j * (1/2) := by
  have a := positive j
  have b := (show (0:ℝ) < 2*j+4 by positivity)
  have c := (show (0:ℝ) < 2*j+3 by positivity)
  rw [env,env,step,pow_succ,Nat.cast_add,Nat.cast_one]
  have e : ((j:ℝ)+1+1)*R*2 ≤ ((j:ℝ)+1)*((2*j+4)*(2*j+3)) := by
    linarith only [mul_le_mul_of_nonneg_left d
      (show (0:ℝ) ≤ j+1 by positivity),mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) r]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right e (pow_nonneg r j)]

structure Safe (R : ℝ) (m : ℕ) : Prop where
  nonnegative : 0 ≤ R
  decay : 4*R ≤ (2*(m:ℝ)+4)*(2*m+3)
  initial : 8*env R m ≤ eps

theorem majorize (t : Safe R m) (j : ℕ) : env R (j+m) ≤ env R m * (1/2)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show j+1+m=j+m+1 by omega,pow_succ,← mul_assoc]
    have h : (m:ℝ) ≤ ↑(j+m) := by exact_mod_cast (show m ≤ j+m by omega)
    have d := t.decay.trans (mul_le_mul
      (show 2*(m:ℝ)+4 ≤ 2*↑(j+m)+4 by linarith only [h])
      (show 2*(m:ℝ)+3 ≤ 2*↑(j+m)+3 by linarith only [h])
      (by positivity) (by positivity))
    exact (shrink t.nonnegative d).trans (mul_le_mul_of_nonneg_right ih (by norm_num))

theorem tail (t : Safe R m) {f : ℕ → ℝ} (a : HasSum f v)
    (b : 0 ≤ C) (e : ∀ j, |f j| ≤ 4*C*env R j) :
    |v - ∑ j ∈ range m, f j| ≤ eps*C := by
  have g := hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1:ℝ)/2 < 1 by norm_num)
  have k := (hasSum_nat_add_iff' m).mpr a
  have h := k.norm_le_of_bounded (g.mul_left (4*C*env R m)) (fun j => by
    rw [Real.norm_eq_abs,mul_assoc]
    exact (e (j+m)).trans (mul_le_mul_of_nonneg_left (majorize t j) (by positivity)))
  rw [Real.norm_eq_abs] at h
  refine h.trans ?_
  norm_num
  linarith only [mul_le_mul_of_nonneg_right t.initial b]

theorem horizontal : Safe 400 32 := by constructor <;> norm_num [env,eps,fact,Nat.factorial]
theorem vertical : Safe 40 16 := by constructor <;> norm_num [env,eps,fact,Nat.factorial]
theorem diagonal : Safe 400 34 := by constructor <;> norm_num [env,eps,fact,Nat.factorial]

end Dipolar.SeriesTail
