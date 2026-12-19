module

public import Dipolar.MixedEstimate
public import Dipolar.FourierCover

/-!
# Integer arrays for mixed differences at an ordinary crossing
-/

@[expose] public section
noncomputable section
open Real Finset Dipolar.EdgeIntervals
open Dipolar.MixedBudget (Weights Pays)
open Dipolar.StripeContact (drop)
open Dipolar.SecondPolynomial (X)
open Dipolar.TriangleSymbol (Z)
open scoped Classical
namespace Dipolar.Stencil

structure Data where
  n : ℕ
  matrix : List (List ℕ)
  widths : List ℕ
  corner : ℕ
  deriving Repr

variable (A : Data)

def c (i j : ℕ) := ((A.matrix[j]?.getD [])[i]?).getD 0
def w (j : ℕ) := A.widths[j]?.getD 0

def weights : Weights :=
  ⟨A.n,A.n,fun i j => c A (i-1) (j-1) / (unit:ℝ),A.corner/(unit:ℝ)⟩

def amounts (i : ℕ) : ℝ := w A (i-1) / (unit:ℝ)
def F (x y : ℝ) :=
  A.corner * (X x * X y) +
    ∑ j ∈ range A.n, ∑ i ∈ range A.n, (c A i j:ℝ) * (drop (i+1) x * drop (j+1) y)

def all (n : ℕ) (p : ℕ → Bool) := (List.range n).all p
def symmetric := all A.n fun i => all A.n fun j => c A i j == c A j i

theorem each {n : ℕ} {p : ℕ → Bool} (a : all n p = true) {i : ℕ} (b : i ∈ range n) :
    p i = true := List.all_eq_true.mp a _ (List.mem_range.mpr (mem_range.mp b))

theorem positive : 0 < (unit:ℝ) := by norm_num [unit]

theorem signs : MixedBudget.valid (weights A) :=
  ⟨div_nonneg (Nat.cast_nonneg _) positive.le,fun _ _ => div_nonneg (Nat.cast_nonneg _) positive.le⟩

theorem eq (x y : ℝ) : (unit:ℝ) * MixedBudget.symbol (weights A) x y = F A x y := by
  have d (v : ℝ) : drop 1 v = X v := by simp [drop,EdgeSeries.cosine,X]
  unfold MixedBudget.symbol MixedBudget.total
  simp only [F,weights,d,Nat.add_sub_cancel,mul_add,mul_sum,← mul_assoc,
    mul_div_cancel₀ _ positive.ne']

theorem swap (p : symmetric A = true) (x y : ℝ) : F A x y = F A y x := by
  rw [F,F,mul_comm (X y),sum_comm]
  congr 1
  refine sum_congr rfl fun i u => sum_congr rfl fun j v => ?_
  rw [show c A i j = c A j i from eq_of_beq (each (each p u) v),mul_comm (drop (j+1) y)]

theorem canonical {x y u v : ℝ} (i : X x = X u) (j : X y = X v) :
    F A x y = F A u v := by simp only [F,i,j,drop,CornerChart.same i,CornerChart.same j]

@[fun_prop] theorem continuous : Continuous (fun t : ℝ × ℝ => F A t.1 t.2) := by
  unfold F X drop EdgeSeries.cosine
  fun_prop

theorem test {h : ℕ} (b : ∀ x y, F A x y ≤ unit * Z h (TriangleLift.split h) x y) :
    Pays h (weights A) := by
  intro x y
  exact le_of_mul_le_mul_left (by rw [eq];exact b x y) positive

end Dipolar.Stencil
