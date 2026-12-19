module

public import Lattice.FlowLogistic
public import Lattice.LevelCooling

/-!
# A continuous odd regularization of the thermal phase
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped Classical
open Lattice.FlowLogistic
open Lattice.LevelCooling (tail tail_range)
namespace Lattice.WavePhase

variable {T τ x y : ℝ}

/-- Linear interpolation across the resonant strip in energy units. -/
def phase (T τ x : ℝ) : ℝ :=
  x / max |x| τ * c (max |x| τ / T)

def slope (T τ : ℝ) := 6/τ * (1+T/τ)

theorem odd (T τ x : ℝ) : phase T τ (-x) = -phase T τ x := by
  rw [phase,phase,abs_neg,neg_div,neg_mul]

theorem away (hτ : 0 < τ) (e : τ ≤ |x|) : phase T τ x = c (x/T) := by
  rw [phase,max_eq_left e]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at e ⊢
    rw [div_self (hτ.trans_le e).ne',one_mul]
  · rw [abs_of_nonpos h] at e ⊢
    rw [div_neg,div_self (neg_ne_zero.mp (hτ.trans_le e).ne'),neg_div,c_odd]
    ring

theorem identity (hx : 0 < x) : c x = 1+2/(exp x-1) := by
  have h : 0 < exp x-1 := by linarith [add_one_le_exp x]
  unfold c
  field_simp
  ring

theorem one_le (h : 0 < x) : 1 ≤ c x := by
  rw [identity h]
  have : 0 < exp x-1 := by linarith [add_one_le_exp x]
  exact le_add_of_nonneg_right (by positivity)

theorem decreasing (h : 0 < x) (e : x ≤ y) : c y ≤ c x := by
  rw [identity h,identity (h.trans_le e)]
  gcongr
  linarith [add_one_le_exp x]

theorem positive_gap (hT : 0 < T) (hτ : 0 < τ) (hx : τ ≤ x) (e : x ≤ y) :
    c (x/T) - c (y/T) ≤ 2/τ * (1+T/τ) * (y-x) := by
  have xp := div_pos (hτ.trans_le hx) hT
  have yp := div_pos ((hτ.trans_le hx).trans_le e) hT
  have hx' : τ/T ≤ exp (x/T)-1 := by
    linarith [div_le_div_of_nonneg_right hx hT.le,add_one_le_exp (x/T)]
  have px := (div_pos hτ hT).trans_le hx'
  have py : 0 < exp (y/T)-1 := by linarith [add_one_le_exp (y/T)]
  have diff : exp (y/T)-exp (x/T) ≤ exp (y/T)*((y-x)/T) := by
    have v := mul_le_mul_of_nonneg_left (add_one_le_exp (x/T-y/T)) (exp_pos (y/T)).le
    rw [← exp_add,show y/T+(x/T-y/T) = x/T by ring] at v
    rw [sub_div]
    linarith
  have t : 1 / (exp (x/T)-1) ≤ T/τ :=
    (one_div_le_one_div_of_le (div_pos hτ hT) hx').trans_eq (by rw [one_div, inv_div])
  have b : exp (y/T) / (exp (y/T)-1) ≤ 1+T/τ := by
    have r : exp (y/T) / (exp (y/T)-1) = 1+1/(exp (y/T)-1) := by
      field_simp; ring
    rw [r]
    have v : exp (x/T)-1 ≤ exp (y/T)-1 := by gcongr
    exact add_le_add_right ((one_div_le_one_div_of_le px v).trans t) _
  calc
    _ = 2 * ((exp (y/T)-exp (x/T)) / (exp (y/T)-1)) * (1/(exp (x/T)-1)) := by
      rw [identity xp,identity yp]
      field_simp
      ring
    _ ≤ 2 * (exp (y/T)*((y-x)/T) / (exp (y/T)-1)) * (1/(exp (x/T)-1)) := by gcongr
    _ = 2 * (exp (y/T)/(exp (y/T)-1)) * ((y-x)/T) * (1/(exp (x/T)-1)) := by ring
    _ ≤ 2 * (1+T/τ) * ((y-x)/T) * (T/τ) := by
      have := sub_nonneg.mpr e
      gcongr
    _ = _ := by field_simp

theorem gap (hT : 0 < T) (hτ : 0 < τ) (hx : τ ≤ x) (hy : τ ≤ y) :
    |c (x/T)-c (y/T)| ≤ 2/τ * (1+T/τ) * |x-y| := by
  rcases le_total x y with e|e
  · rw [abs_sub_comm, abs_of_nonpos (sub_nonpos.mpr (decreasing
      (div_pos (hτ.trans_le hx) hT) (div_le_div_of_nonneg_right e hT.le))),
      neg_sub,abs_of_nonpos (sub_nonpos.mpr e),neg_sub]
    exact positive_gap hT hτ hx e
  · rw [abs_of_nonpos (sub_nonpos.mpr (decreasing
      (div_pos (hτ.trans_le hy) hT) (div_le_div_of_nonneg_right e hT.le))),
      neg_sub,abs_of_nonneg (sub_nonneg.mpr e)]
    exact positive_gap hT hτ hy e

theorem clip (hτ : 0 < τ) (x : ℝ) : |x / max |x| τ| ≤ 1 := by
  have h := hτ.trans_le (le_max_right |x| τ)
  rw [abs_div,abs_of_pos h,div_le_one h]
  exact le_max_left _ _

theorem radial (τ x y : ℝ) : |max |x| τ - max |y| τ| ≤ |x-y| :=
  (abs_max_sub_max_le_abs _ _ _).trans (abs_abs_sub_abs_le_abs_sub _ _)

theorem clip_gap (hτ : 0 < τ) (x y : ℝ) :
    |x/max |x| τ - y/max |y| τ| ≤ 2/τ * |x-y| := by
  let a := max |x| τ
  let b := max |y| τ
  have ha : τ ≤ a := le_max_right _ _
  have pa := hτ.trans_le ha
  have pb : 0 < b := hτ.trans_le (le_max_right _ _)
  have e : x/a-y/b = ((x-y)-(y/b)*(a-b))/a := by field_simp; ring
  rw [e,abs_div,abs_of_pos pa]
  calc
    _ ≤ (|x-y|+|y/b| * |a-b|)/a := by rw [← abs_mul];gcongr;exact abs_sub _ _
    _ ≤ (|x-y|+1*|x-y|)/τ := by
      exact div_le_div₀ (by positivity) (add_le_add le_rfl (mul_le_mul (clip hτ y) (radial τ x y)
        (abs_nonneg _) zero_le_one)) hτ ha
    _ = _ := by ring

theorem lipschitz (hT : 0 < T) (hτ : 0 < τ) (x y : ℝ) :
    |phase T τ x - phase T τ y| ≤ slope T τ * |x-y| := by
  let a := max |x| τ
  let b := max |y| τ
  have ha : τ ≤ a := le_max_right _ _
  have hb : τ ≤ b := le_max_right _ _
  have pa := hτ.trans_le ha
  have u : |c (a/T)| ≤ 1+2*(T/τ) := by
    refine (c_bound_pos (div_pos pa hT)).trans ?_
    rw [div_div_eq_mul_div,← mul_div_assoc]
    gcongr
  have v : |c (a/T)-c (b/T)| ≤ 2/τ*(1+T/τ)*|x-y| :=
    (gap hT hτ ha hb).trans (mul_le_mul_of_nonneg_left (radial τ x y) (by positivity))
  have e : phase T τ x - phase T τ y =
      (x/a-y/b)*c (a/T)+y/b*(c (a/T)-c (b/T)) := by
    change x/a*c (a/T)-y/b*c (b/T) = _
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul (clip_gap hτ x y) u (abs_nonneg _) (by positivity))
    (mul_le_mul (clip hτ y) v (abs_nonneg _) zero_le_one)).trans
  unfold slope
  rw [← sub_nonneg]
  convert (show 0 ≤ (2/τ)*|x-y| by positivity) using 1
  ring

theorem continuous (hT : 0 < T) (hτ : 0 < τ) : Continuous (phase T τ) := by
  have hn : 0 ≤ slope T τ := by unfold slope;positivity
  have v : LipschitzWith ⟨slope T τ,hn⟩ (phase T τ) := by
    refine lipschitzWith_iff_dist_le_mul.mpr ?_
    intro x y
    rw [Real.dist_eq,Real.dist_eq]
    exact lipschitz hT hτ x y
  exact v.continuous

#print axioms lipschitz

end Lattice.WavePhase
