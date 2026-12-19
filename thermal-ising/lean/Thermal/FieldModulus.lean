module

public import Thermal.FieldEnvelope

/-!
# Power and logarithmic moduli of the magnetization
-/

@[expose] public section
noncomputable section
open Filter Topology Finset
open Thermal.Grid
open Thermal.FieldMass Thermal.FieldEnvelope
namespace Thermal.FieldModulus

variable {d : ℕ} [NeZero d] {s K H t a b : ℝ} {m : ℝ → ℝ}

/-- For a tail of exponent d + α the logarithmic case is α = 1. -/
def modulus (α t : ℝ) :=
  if α = 1 then 1 / Real.sqrt (Real.log (2/t)) else t^((1-α)/(1+α))

def factor (d : ℕ) (s K H : ℝ) :=
  if s = (d:ℝ)+1 then
    constant K H (1/Real.sqrt (Real.log 2)) (coefficient d d / 2)
  else constant K H 1 (coefficient d (s-1))

theorem factor_pos (d : ℕ) (s K H : ℝ) : 0 < factor d s K H := by
  unfold factor
  split <;> exact positive ..

theorem power_bound (hs : (d:ℝ) < s) (u : s < (d:ℝ)+1) (hp : 0 < H)
    (v : Inequality d (s-1) K H m) (p : 0 < t) (w : t ≤ 1/2) (a : ℝ) :
    m (a+t) - m a ≤ factor d s K H * modulus (s-d) t := by
  let α := s-(d:ℝ)
  let z := (1-α)/(1+α)
  let y := -2/(1+α)
  let R := t^y
  have e : 0 < α := sub_pos.mpr hs
  have h : α < 1 := by unfold α;linarith
  have r : 1 ≤ R := Real.one_le_rpow_of_pos_of_le_one_of_nonpos p
    (by linarith) (by unfold y; exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have bound := FieldMass.power (d := d) (q := s-1) (by linarith) r
  have prod : R^((d:ℝ)-(s-1)) * (t^z)^2 = 1 := by
    unfold R
    rw [← Real.rpow_mul p.le,← Real.rpow_mul_natCast p.le,← Real.rpow_add p]
    have eq : y*((d:ℝ)-(s-1)) + z*(↑(2:ℕ):ℝ) = 0 := by
      have a0 : 0 < 1+α := by positivity
      rw [show (d:ℝ)-(s-1) = 1-α by unfold α;ring]
      unfold y z
      push_cast
      field_simp
      ring
    rw [eq,Real.rpow_zero]
  have small : R*t*t^z = 1 := by
    have eq : y+1+z=0 := by
      have a0 : 0 < 1+α := by positivity
      unfold y z
      field_simp
      ring
    calc
      _ = t^y * t^(1:ℝ) * t^z := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add p,← Real.rpow_add p,eq,Real.rpow_zero]
  have hb := v R (zero_lt_one.trans_le r) a (a+t)
  rw [add_sub_cancel_left,mul_assoc H R t] at hb
  rw [factor,ite_eq_right u.ne,modulus,ite_eq_right h.ne]
  apply scalar (coefficient_pos ..) hp (by positivity) (sub_nonneg.mpr
    (FieldEnvelope.monotone v hp (le_add_of_nonneg_right p.le))) _ small.le hb
  have k := mul_le_mul_of_nonneg_right bound (sq_nonneg (t^z))
  rwa [mul_assoc,prod,mul_one] at k

theorem log_bound (hp : 0 < H) (v : Inequality d d K H m)
    (p : 0 < t) (w : t ≤ 1/2) (a : ℝ) :
    m (a+t) - m a ≤ factor d (d+1) K H * modulus 1 t := by
  let R := 1/t
  let x := Real.log (2/t)
  have r : 2 ≤ R := by unfold R; rw [le_div_iff₀ p]; linarith
  have rp : 0 < R := by linarith
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have le : Real.log 2 ≤ x := Real.log_le_log (by norm_num)
    ((le_div_iff₀ p).mpr (by linarith))
  have q := pos.trans_le le
  have small : R*t*(1/Real.sqrt x) ≤ 1/Real.sqrt (Real.log 2) := by
    rw [show R*t = 1 from one_div_mul_cancel p.ne',one_mul]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr pos) (Real.sqrt_le_sqrt le)
  have right := v R rp a (a+t)
  rw [add_sub_cancel_left,mul_assoc H R t] at right
  rw [factor,ite_eq_left rfl,modulus,ite_eq_left rfl]
  apply scalar (half_pos (coefficient_pos d d)) hp (by positivity) (sub_nonneg.mpr
    (FieldEnvelope.monotone v hp (le_add_of_nonneg_right p.le))) _ small right
  rw [div_pow,one_pow,Real.sq_sqrt q.le,← div_eq_mul_one_div,le_div_iff₀ q]
  have lower := logarithmic d r
  rw [show 2*R = 2/t by unfold R;ring] at lower
  exact lower

/-- A single constant for all fields and all equations of state satisfying
the same two-copy inequality. -/
theorem estimate (hs : (d:ℝ) < s) (u : s ≤ (d:ℝ)+1) (hp : 0 < H)
    (v : Inequality d (s-1) K H m) (a : ℝ) (p : 0 < t) (w : t ≤ 1/2) :
    0 ≤ m (a+t) - m a ∧ m (a+t) - m a ≤ factor d s K H * modulus (s-d) t := by
  refine ⟨sub_nonneg.mpr (FieldEnvelope.monotone v hp (le_add_of_nonneg_right p.le)),?_⟩
  rcases u.eq_or_lt with rfl|h
  · rw [add_sub_cancel_right] at v
    rw [add_sub_cancel_left]
    exact log_bound hp v p w a
  exact power_bound hs h hp v p w a

#print axioms estimate

end Thermal.FieldModulus
