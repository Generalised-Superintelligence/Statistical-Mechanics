module

public import Dipolar.StencilBounds
public import Dipolar.LayerNarrow

/-!
# Integer tests for the directional weights and their tail constraints
-/

@[expose] public section
noncomputable section
open Finset Dipolar.EdgeIntervals
open Dipolar.Stencil (Data c w weights amounts)
open Dipolar.HermiteWeights (short long H)
open Dipolar.TriangleLift (small step)
open Dipolar.FirstBand (s)
open Dipolar.RunLength (E)
open Dipolar.RunEnergy (U)
open Dipolar.RunSeries (line)
open Dipolar.StaggeredSelection (zetaThree)
open scoped Classical
open Dipolar.StencilBounds (upper lower credit)
open Dipolar.MixedWeights (Admissible mass score)
open Dipolar.MixedMany (Scheme total)
open Dipolar.MixedAxis (reserve)
namespace Dipolar.StencilBudget

def earned (A : Data) (Q : ℕ) :=
  2*Q * ∑ i ∈ range A.n, (i+1)*w A i

def tail (h : ℕ) (z : Table) (A : Data) :=
  Stencil.all A.n fun j =>
    decide ((↑(∑ i ∈ range A.n with j < i, w A i):ℤ) ≤ 2 * credit h z (j+1))

def pair (A : Data) :=
  Stencil.all A.n fun j =>
    let M := 2*∑ i ∈ range A.n, c A i j
    decide (w A j ≤ M) && Stencil.all A.n fun i => decide (w A j + c A i j ≤ M)

def many (A : Data) (Q : ℕ) :=
  Stencil.all A.n fun j =>
    decide (w A j * Q ≤ 2*∑ i ∈ range A.n, c A i j * min (i+1) Q) &&
      Stencil.all A.n fun k => Stencil.all (k+1) fun i => decide (c A k j ≤ c A i j)

variable {h b j i Q : ℕ} {z : Table} {A : Data}

theorem valid (v : Verified h z b) (u : tail h z A = true) (e : j ∈ range A.n) :
    (∑ i ∈ range A.n with j < i, amounts A (i+1)) ≤ 2 * reserve h (j+1) := by
  have d := of_decide_eq_true (Stencil.each u e)
  have r : (↑(∑ i ∈ range A.n with j < i, w A i):ℝ) ≤ 2 * (credit h z (j+1):ℝ) := by
    exact_mod_cast d
  apply le_of_mul_le_mul_left _ Stencil.positive
  rw [Nat.cast_sum] at r
  simp only [amounts,Nat.add_sub_cancel,mul_sum,mul_div_cancel₀ _ Stencil.positive.ne']
  linarith only [r,StencilBounds.budget v (j+1)]

theorem amount (A : Data) (j : ℕ) : 0 ≤ amounts A (j+1) :=
  div_nonneg (Nat.cast_nonneg _) Stencil.positive.le

theorem sum (A : Data) (j : ℕ) :
    unit * mass (weights A) (j+1) = ∑ i ∈ range A.n, (c A i j:ℝ) := by
  simp only [mass,weights,Nat.add_sub_cancel,mul_sum,mul_div_cancel₀ _ Stencil.positive.ne']

theorem both {a b : Bool} (e : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using e

theorem two (v : Verified h z b) (f : A.n < h) (t : tail h z A = true) (a : pair A = true) :
    Admissible h (weights A) (amounts A) := by
  refine ⟨f,Stencil.signs _,fun j _ => amount A j,?_,?_,fun j e => valid v t e⟩
  · intro j e
    have d := of_decide_eq_true (both (Stencil.each a e)).1
    apply le_of_mul_le_mul_left _ Stencil.positive
    rw [amounts,Nat.add_sub_cancel,mul_div_cancel₀ _ Stencil.positive.ne',mul_left_comm, sum]
    exact_mod_cast d
  intro j e i p
  have d := of_decide_eq_true (Stencil.each (both (Stencil.each a e)).2 p)
  rw [le_sub_iff_add_le]
  apply le_of_mul_le_mul_left _ Stencil.positive
  rw [mul_add,mul_left_comm (unit:ℝ) 2,sum]
  simp only [amounts,weights,Nat.add_sub_cancel,mul_div_cancel₀ _ Stencil.positive.ne']
  exact_mod_cast d

theorem scheme (v : Verified h z b) (f : A.n < h) (t : tail h z A = true)
    (a : many A Q = true) : Scheme h Q (weights A) (amounts A) := by
  refine ⟨f,Stencil.signs _,fun j _ => amount A j,?_,?_,fun j e => valid v t e⟩
  · intro j e i k r u
    have s := Stencil.each (both (Stencil.each a e)).2 (mem_range.mpr u)
    have d := of_decide_eq_true (Stencil.each s (mem_range.mpr (Nat.lt_succ_of_le r)))
    simp only [weights,Nat.add_sub_cancel]
    exact div_le_div_of_nonneg_right (by exact_mod_cast d) Stencil.positive.le
  intro j e
  have d := of_decide_eq_true (both (Stencil.each a e)).1
  apply le_of_mul_le_mul_left _ Stencil.positive
  rw [MixedRank.rate,mul_left_comm (unit:ℝ) 2]
  simp only [weights,amounts,Nat.add_sub_cancel,mul_sum,← mul_assoc,
    mul_div_cancel₀ _ Stencil.positive.ne']
  simp only [mul_sum,← mul_assoc] at d
  exact_mod_cast d

theorem total_eq (A : Data) (Q : ℕ) :
    unit * total Q (weights A) (amounts A) = (earned A Q:ℝ) := by
  rw [total,earned,mul_left_comm]
  push_cast
  simp only [amounts,weights,Nat.add_sub_cancel]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun j e => ?_
  rw [mul_left_comm,mul_div_cancel₀ _ Stencil.positive.ne']

theorem score_eq (A : Data) : unit * score (weights A) (amounts A) = (earned A 2:ℝ) := by
  rw [← total_eq]
  norm_num [score,total]

end Dipolar.StencilBudget
