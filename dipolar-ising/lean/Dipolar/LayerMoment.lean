module

public import Dipolar.LayerCount

/-!
# An exact summable majorant for the vertical interface energy
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary
open Dipolar.FiniteChange
open Dipolar.FirstBand (s)
open Dipolar.OrdinaryTie (phase read)
open Dipolar.FlipEnergy (link)
open Dipolar.OpenHamiltonian (coupling)
open Dipolar.MixedStripe (columns heights)
open Dipolar.RunSite (price)
open Dipolar.RunEnergy (expense)
open Dipolar.RunLength (E)
open Dipolar.PatternTable (run)
open scoped Classical
open Real
open Dipolar.LayerCount (overlap loss runs)
namespace Dipolar.LayerMoment

def debit (d : ℤ) : ℝ := if d = 0 then 1645/1000 else 1 / |(d:ℝ)|
def tail (d : ℤ) (n : ℕ) : ℝ := 1 / √((d:ℝ)^2 + n*(n+1:ℝ))
def term (d : ℤ) (k : ℕ) := (k+1:ℝ) * interaction (d,↑(k+1:ℕ))

theorem positive (d : ℤ) : 0 ≤ debit d := by unfold debit;split <;> positivity

theorem radical {x r : ℝ} (a : 0 ≤ r) (p : r < x) :
    r * x ^ (-(3/2:ℝ)) ≤ 1 / √(x-r) - 1 / √(x+r) := by
  have h : 0 < x := by linarith
  have e := Real.sq_sqrt (show 0 ≤ x-r by linarith)
  have f := Real.sq_sqrt (show 0 ≤ x+r by linarith)
  have g := Real.sq_sqrt h.le
  have u : √(x-r) * √(x+r) ≤ x := by nlinarith [sq_nonneg (√(x-r)-√(x+r))]
  have v : √(x-r) + √(x+r) ≤ 2*√x := by
    nlinarith [Real.sqrt_nonneg (x-r),Real.sqrt_nonneg (x+r),Real.sqrt_nonneg x]
  have s : 0 < √(x-r) := Real.sqrt_pos_of_pos (by linarith)
  have t : 0 < √(x+r) := by positivity
  have b : 1/√(x-r) - 1/√(x+r) = 2*r / (√(x-r)*√(x+r)*(√(x-r)+√(x+r))) := by
    field_simp
    nlinarith only [e,f]
  rw [b,GaussianMoment.value h]
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul u v (by positivity) h.le))
  apply le_of_eq
  field_simp
  ring_nf
  rw [g]

variable {d : ℤ}

theorem drop (p : d ≠ 0) (n : ℕ) : term d n ≤ tail d n - tail d (n+1) := by
  have h : (d:ℝ) ≠ 0 := by exact_mod_cast p
  have e := radical (show (0:ℝ) ≤ n+1 by positivity)
    (show (n:ℝ)+1 < (d:ℝ)^2 + (n+1:ℝ)^2 by nlinarith [sq_pos_of_ne_zero h,Nat.cast_nonneg (α:=ℝ) n])
  simp only [term,interaction,radiusSq,tail,Int.cast_natCast,Nat.cast_succ,Int.cast_add,Int.cast_one]
  rwa [show (d:ℝ)^2 + (n+1:ℝ)^2 - (n+1:ℝ) = (d:ℝ)^2+n*(n+1:ℝ) by ring,
    show (d:ℝ)^2 + (n+1:ℝ)^2 + (n+1:ℝ) = (d:ℝ)^2+(n+1:ℝ)*(n+1+1:ℝ) by ring] at e

theorem nn (d : ℤ) (k : ℕ) : 0 ≤ term d k := mul_nonneg (by positivity) (nonnegative _)

theorem partial_sum (d : ℤ) (N : ℕ) : ∑ k ∈ range N, term d k ≤ debit d := by
  by_cases p : d = 0
  · subst d
    have b : HasSum (fun k : ℕ => 1/(↑(k+1:ℕ):ℝ)^2) (π^2/6) :=
      (hasSum_nat_add_iff (f:=fun k : ℕ => 1/(k:ℝ)^2) 1).mpr (by simpa using hasSum_zeta_two)
    have t (k : ℕ) : term 0 k = 1/(↑(k+1:ℕ):ℝ)^2 := by
      rw [term,RunSite.axis,StaggeredSelection.cube,Nat.cast_succ]
      field_simp
    simp_rw [t]
    refine le_trans (b.summable.sum_le_tsum (range N) (fun _ _ => by positivity)) ?_
    rw [b.tsum_eq]
    rw [debit,ite_eq_left rfl]
    nlinarith [Real.pi_lt_d4,Real.pi_pos]
  calc
    _ ≤ ∑ k ∈ range N, (tail d k - tail d (k+1)) := sum_le_sum fun k _ => drop p k
    _ ≤ tail d 0 := by rw [sum_range_sub'];exact sub_le_self _ (by unfold tail;positivity)
    _ = debit d := by simp [tail,debit,p,Real.sqrt_sq_eq_abs]

theorem finite (d : ℤ) : Summable (term d) :=
  summable_of_sum_range_le (nn d) (partial_sum d)

theorem bound (d : ℤ) : ∑' k, term d k ≤ debit d :=
  Real.tsum_le_of_sum_range_le (nn d) (partial_sum d)

end Dipolar.LayerMoment
