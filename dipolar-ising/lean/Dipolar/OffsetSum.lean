module

public import Dipolar.OffsetTaylor

/-!
# Cancellation of the four-periodic component of rounding

The partial sums of the centered rounding offsets fit in an interval
of length one half. Centering that interval at zero bounds both end
terms in the discrete integration by parts.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.WindowProfile Dipolar.OddMesh Dipolar.OffsetDerivative
open Dipolar.Frequency
open Dipolar.WideEnclosure (loc)
open Dipolar.TailMoments (width)
open Dipolar.WidePowers (dim)

namespace Dipolar.OffsetSum

def wave (i : ℕ) : ℝ := if i%4 = 0 then 1/4 else if i%4 = 2 then -1/4 else -1/8

theorem range_wave (i : ℕ) : |wave i| ≤ 1/4 := by
  unfold wave
  split_ifs <;> norm_num

theorem increment (i : ℕ) : wave (i+1) - wave i = residue i - 1/8 := by
  have t : i%4 = 0 ∨ i%4 = 1 ∨ i%4 = 2 ∨ i%4 = 3 := by omega
  rcases t with e|e|e|e <;>
    rw [wave,wave,residue,show (i+1)%4=(i%4+1)%4 by omega,e] <;> norm_num

theorem telescope (f : ℕ → ℝ) (h : ℕ) :
    ∑ i ∈ range h, (residue i - 1/8)*f (i+1) =
      wave h*f h - wave 0*f 0 - ∑ i ∈ range h, wave i*(f (i+1)-f i) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ,sum_range_succ,ih,← increment]
    ring

variable {h i : ℕ} {q : Zone} {x y : ℝ}

theorem point (e : i ≤ h) : loc h i ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (by positivity) (dim h).le,?_⟩
  rw [loc,div_le_iff₀ (dim h),one_mul,width]
  linarith only [show (i:ℝ) ≤ h by exact_mod_cast e]

theorem distance (h i : ℕ) : |loc h (i+1)-loc h i| = 1/width h := by
  unfold loc
  rw [← sub_div,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,abs_of_pos]
  exact one_div_pos.mpr (dim h)

theorem variation (u : Inside q x y) (h : ℕ) :
    |∑ i ∈ range h, wave i*((G q x y).fn (loc h (i+1)) - (G q x y).fn (loc h i))| ≤
      lip q*area x y/4 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (sum_le_sum (g:=fun _ => 1/4*(lip q*area x y*(1/width h))) ?_) ?_
  · intro i e
    have v := mem_range.mp e
    have k := continuous_bound u (point v.le) (point v)
    rw [distance] at k
    exact JumpCurve.times (range_wave i) k
  · rw [sum_const,card_range,nsmul_eq_mul]
    have a : (h:ℝ) ≤ width h := by unfold width;linarith
    have l : 0 ≤ lip q := by cases q <;> norm_num [lip]
    have t := dim h
    have w := area_nn x y
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right a (mul_nonneg l w)]

theorem centered (u : Inside q x y) (h : ℕ) :
    |∑ i ∈ range h, (residue i-1/8)*(G q x y).fn (site h i)| ≤
      (bound q + lip q)*area x y/4 := by
  rw [show (∑ i ∈ range h, (residue i-1/8)*(G q x y).fn (site h i)) = _
    from telescope (fun i => (G q x y).fn (loc h i)) h]
  simp only [show loc h 0 = 0 by simp [loc],origin,mul_zero,sub_zero]
  have e := JumpCurve.times (range_wave h) (regular u (point (le_refl h))).2.1
  exact (JumpCurve.minus e (variation u h)).trans (by apply le_of_eq;ring)

theorem contribution (u : Inside q x y) (t : 32 ≤ width h) :
    (∑ i ∈ range h, (residue i-1/8)/width h * (G q x y).fn (site h i)) /width h ≤
      (bound q + lip q)/4096 * area x y := by
  simp_rw [div_mul_eq_mul_div]
  rw [← sum_div,div_div,div_le_iff₀ (mul_pos (dim h) (dim h))]
  refine (le_of_abs_le (centered u h)).trans ?_
  have z : 0 ≤ bound q + lip q := by cases q <;> norm_num [lip,bound]
  have e : 1024 ≤ width h * width h := by nlinarith only [t]
  linarith only [mul_le_mul_of_nonneg_left e (mul_nonneg z (area_nn x y))]

end Dipolar.OffsetSum
