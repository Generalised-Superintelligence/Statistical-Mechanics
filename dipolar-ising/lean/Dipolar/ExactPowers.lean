module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Positivity

/-!
# Integer certificates for inverse three-halves powers

Each integer weight is rounded in the direction that lowers the
corresponding summand. The certificate is evaluated by the kernel.
-/

@[expose] public section
noncomputable section
open Real
namespace Dipolar.ExactPowers

def power (m : ℕ) := (m:ℝ) ^ (-(3/2:ℝ))

def scale : ℕ := 1000000000

def down (m : ℕ) := Nat.sqrt (scale^2 / m^3)

theorem radical (m : ℕ) : power m = 1 / √((m:ℝ)^3) := by
  rw [power,Real.rpow_neg (by positivity),one_div,Real.sqrt_eq_rpow,
    ← Real.rpow_natCast_mul (by positivity)]
  norm_num

theorem enclosure (m : ℕ) :
    (down m:ℝ) ≤ scale * power m ∧ (scale:ℝ) * power m ≤ down m + 1 := by
  by_cases h : m = 0
  · norm_num [h,down,radical]
  have p : 0 < m := Nat.pos_of_ne_zero h
  have k : 0 < m^3 := by positivity
  have l : down m ^ 2 * m^3 ≤ scale^2 :=
    (Nat.le_div_iff_mul_le k).mp (by rw [sq]; exact Nat.sqrt_le _)
  have u : scale^2 < (down m + 1)^2 * m^3 :=
    (Nat.div_lt_iff_lt_mul k).mp (Nat.lt_succ_sqrt' _)
  rw [radical,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  constructor <;> rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,
    Real.sq_sqrt (by positivity)]
  · exact_mod_cast l
  · exact_mod_cast u.le

abbrev Term := ℕ × ℤ

def estimate (e : Term) : ℤ := e.2 * ((down e.1:ℤ) + if e.2 < 0 then 1 else 0)
def certificate (l : List Term) := (l.map estimate).sum
def value (l : List Term) := (l.map (fun e => (e.2:ℝ) * power e.1)).sum

theorem estimate_le (e : Term) : (estimate e:ℝ) ≤ scale * ((e.2:ℝ) * power e.1) := by
  rw [estimate,mul_left_comm]
  by_cases h : e.2 < 0
  · simp only [ite_eq_left h,Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_one]
    exact mul_le_mul_of_nonpos_left (enclosure _).2 (by exact_mod_cast h.le)
  · simp only [ite_eq_right h,add_zero,Int.cast_mul,Int.cast_natCast]
    exact mul_le_mul_of_nonneg_left (enclosure _).1 (by exact_mod_cast le_of_not_gt h)

theorem bound (l : List Term) : (certificate l:ℝ) ≤ scale * value l := by
  induction l with
  | nil => simp [certificate,value]
  | cons e l ih =>
    rw [show certificate (e::l) = estimate e + certificate l by simp [certificate],
      show value (e::l) = (e.2:ℝ) * power e.1 + value l by simp [value],Int.cast_add,mul_add]
    exact add_le_add (estimate_le _) ih

end Dipolar.ExactPowers
