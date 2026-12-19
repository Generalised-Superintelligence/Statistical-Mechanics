module

public import Thermal.FieldMass

/-!
# A scalar estimate for a uniform field modulus
-/

@[expose] public section
noncomputable section
open Filter Topology Finset
open Thermal.Grid
namespace Thermal.FieldEnvelope

variable {c H M K A x t u : ℝ} {d : ℕ} {q : ℝ}

/-- The pressure bound is available at every positive auxiliary scale. -/
def Inequality (d : ℕ) (q K H : ℝ) (m : ℝ → ℝ) :=
  ∀ R, 0 < R → ∀ a b, mass d q R * (m b-m a)^2 ≤ K + H*R*(b-a)*(m b-m a)

theorem monotone {m : ℝ → ℝ} (v : Inequality d q K H m) (hp : 0 < H) :
    Monotone m := by
  intro a b ab
  rcases ab.eq_or_lt with rfl|t
  · exact le_rfl
  by_contra! h
  let D := H*(b-a)*(m a-m b)
  have p : 0 < D := mul_pos (mul_pos hp (sub_pos.mpr t)) (sub_pos.mpr h)
  let R := (|K|+1)/D
  have r : 0 < R := by unfold R; positivity
  have n : 0 ≤ mass d q R := tsum_nonneg (kernel_nonneg q r)
  have left := mul_nonneg n (sq_nonneg (m b-m a))
  have eq : H*R*(b-a)*(m b-m a) = -(|K|+1) := by
    rw [show H*R*(b-a)*(m b-m a) = -(R*D) by unfold D;ring]
    rw [show R*D = _ from div_mul_cancel₀ _ p.ne']
  linarith [v R r a b, le_abs_self K]

def constant (K H M c : ℝ) := max 1 ((|K|+H*M)/c)

theorem positive (K H M c : ℝ) : 0 < constant K H M c :=
  zero_lt_one.trans_le (le_max_left ..)

theorem scalar (cp : 0 < c) (hp : 0 < H) (s : 0 < u) (y : 0 ≤ x)
    (a : c ≤ A*u^2) (b : t*u ≤ M) (v : A*x^2 ≤ K + H*t*x) :
    x ≤ constant K H M c * u := by
  let z := x/u
  have e : z*u = x := div_mul_cancel₀ x s.ne'
  have p : 0 ≤ z := div_nonneg y s.le
  have k : c*z^2 ≤ K + H*M*z := by
    calc
      _ ≤ A*u^2*z^2 := mul_le_mul_of_nonneg_right a (sq_nonneg z)
      _ = A*x^2 := by rw [← e];ring
      _ ≤ _ := v.trans (by
        rw [show H*t*x = H*(t*u)*z by rw [← e]; ring]
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b hp.le) p))
  rw [← e]
  apply mul_le_mul_of_nonneg_right _ s.le
  rcases le_or_gt z 1 with u|u
  · exact u.trans (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  rw [le_div_iff₀ cp]
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans u)
  have h := (le_abs_self K).trans (le_mul_of_one_le_right (abs_nonneg K) u.le)
  nlinarith

end Thermal.FieldEnvelope
