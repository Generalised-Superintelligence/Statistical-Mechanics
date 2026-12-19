module

public import Dipolar.AngularRounding

/-!
# Truncation of nonnegative products at degree four
-/

@[expose] public section
noncomputable section
open Real Filter Topology
open Dipolar.GaussianProduct Dipolar.GaussianTheta
open Dipolar.SecondPolynomial (X)
open Dipolar.AngularTable
open Dipolar.AngularRounding
namespace Dipolar.AngularEvaluation

def value (a : Jet) (t : ℝ) : ℝ := a.a+a.b*t+a.c*t^2+a.d*t^3+a.e*t^4
def column (i k : ℕ) (t : ℝ) := value (stages i k).2 t / (B:ℝ)^k
def derivative (i k : ℕ) (t : ℝ) := value (stages i k).1 t / (B:ℝ)^k

variable {t : ℝ}

theorem positive (a : Jet) (ht : 0 ≤ t) : 0 ≤ value a t := by unfold value;positivity

theorem plus (a b : Jet) (t : ℝ) : value (add a b) t = value a t+value b t := by
  simp only [value,add,Nat.cast_add]
  ring

theorem scale (s : ℕ) (a : Jet) (t : ℝ) : value (times s a) t = s * value a t := by
  simp only [value,times,Nat.cast_mul]
  ring

theorem multiply (f m : ℕ) (a : Jet) (ht : 0 ≤ t) :
    value (lin f m a) t ≤ (f+(m:ℝ)*t)*value a t := by
  simp only [value,lin,Nat.cast_mul,Nat.cast_add]
  linarith only [show 0 ≤ (m:ℝ)*a.e*t^5 by positivity]

theorem divide (a : Jet) (d : ℕ) (ht : 0 ≤ t) :
    value (reduce a d) t * d ≤ value a t := by
  simp only [value,reduce]
  linear_combination AngularRounding.floor a.a d + t * AngularRounding.floor a.b d +
    t^2 * AngularRounding.floor a.c d + t^3 * AngularRounding.floor a.d d +
    t^4 * AngularRounding.floor a.e d

theorem step (i k : ℕ) (ht : 0 ≤ t) :
    column i (k+1) t ≤ AngularRatio.edge (digit i k) t * column i k t ∧
    derivative i (k+1) t ≤ AngularRatio.edge (digit i k) t * derivative i k t +
      (digit i k)^2 * column i k t := by
  obtain ⟨e,d⟩ := coefficients i k t
  have h (a : Jet) := multiply (F (entry i k)) (M (entry i k)) a ht
  simp_rw [e] at h
  simp only [column,derivative,stages,update,plus,scale,d,pow_succ]
  have r := radix
  constructor
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linear_combination (B:ℝ)^k * h (stages i k).2
  · rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linear_combination (B:ℝ)^k * h (stages i k).1

theorem nonnegative (i k : ℕ) (ht : 0 ≤ t) :
    0 ≤ column i k t ∧ 0 ≤ derivative i k t :=
  ⟨div_nonneg (positive _ ht) (by positivity),div_nonneg (positive _ ht) (by positivity)⟩

end Dipolar.AngularEvaluation
