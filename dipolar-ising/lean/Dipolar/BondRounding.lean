module

public import Dipolar.RunnerUp

/-!
# The optimizing bond and its neighbors
-/

@[expose] public section
noncomputable section
open Real Filter Topology
open Dipolar.RunEnergy (U tail)
open Dipolar.RunLength (E first)
open Dipolar.RunSeries (line)
open Dipolar.FoldedRotation (wave UniformLaw)
open scoped Classical
open Dipolar.LengthScale
open Dipolar.RunnerUp (second gap)
namespace Dipolar.BondRounding

def base (w : ℕ) := ⌊center w⌋₊
def error (w : ℕ) := 201 / center w
def signed (w : ℕ) := 1-2*Int.fract (center w)
def bond (w n : ℕ) := scale w * step w n

variable {w : ℕ}

theorem base_frac (w : ℕ) : (base w : ℝ) = center w - Int.fract (center w) := by
  have h : 0 ≤ center w := mul_nonneg pos.le (Nat.cast_nonneg _)
  rw [base,← Int.cast_natCast, Int.natCast_floor_eq_floor h, Int.self_sub_fract]

theorem small (h : 500 ≤ center w) : error w < 1/2 := by
  rw [error, div_lt_iff₀ (by linarith)]
  linarith

theorem large (h : 500 ≤ center w) : 1 < base w := by
  have : (1:ℝ) < base w := by rw [base_frac]; linarith [Int.fract_lt_one (center w)]
  exact_mod_cast this

theorem width (h : 500 ≤ center w) : 0 < w := by
  by_contra! t
  have : w = 0 := by omega
  norm_num [this,center] at h

theorem middle (h : 500 ≤ center w) : |bond w (base w) - signed w| ≤ error w := by
  have e : |(base w : ℝ) - center w| ≤ 2 := by
    rw [base_frac,abs_le]
    constructor <;> linarith [Int.fract_nonneg (center w),Int.fract_lt_one (center w)]
  have t := EdgeGradient.gradient (width h) (by linarith) e
  rwa [show 1+2*((base w : ℝ)-center w) = signed w by rw [base_frac,signed]; ring] at t

theorem left (h : 500 ≤ center w) : bond w (base w-1) ≤ -1 + error w := by
  have e : (↑(base w - 1:ℕ):ℝ) = center w - Int.fract (center w) - 1 := by
    rw [Nat.cast_sub (by have := large h; omega),base_frac,Nat.cast_one]
  have l : |(↑(base w-1:ℕ):ℝ) - center w| ≤ 2 := by
    rw [e,abs_le]
    constructor <;> linarith [Int.fract_nonneg (center w),Int.fract_lt_one (center w)]
  have t := (abs_le.mp (EdgeGradient.gradient (width h) (by linarith) l)).2
  rw [e] at t
  unfold bond error
  linarith only [t,Int.fract_nonneg (center w)]

theorem right (h : 500 ≤ center w) : 1 - error w ≤ bond w (base w+1) := by
  have e : (↑(base w + 1:ℕ):ℝ) = center w - Int.fract (center w) + 1 := by
    rw [Nat.cast_add_one,base_frac]
  have l : |(↑(base w+1:ℕ):ℝ) - center w| ≤ 2 := by
    rw [e,abs_le]
    constructor <;> linarith [Int.fract_nonneg (center w),Int.fract_lt_one (center w)]
  have t := (abs_le.mp (EdgeGradient.gradient (width h) (by linarith) l)).1
  rw [e] at t
  unfold bond error
  linarith only [t,Int.fract_lt_one (center w)]

theorem round (h : 500 ≤ center w) :
    first w = base w ∨ first w = base w + 1 := by
  have p := large h
  have a := width h
  have hp := factor a
  by_cases b : 0 ≤ step w (base w)
  · left
    apply RunLength.identify a (by omega) (sub_nonneg.mp b)
    right
    have e : bond w (base w-1) < 0 := by linarith only [left h,small h]
    exact sub_neg.mp (neg_of_mul_neg_right e hp.le)
  right
  refine RunLength.identify a (by omega) (sub_nonneg.mp ?_) (.inr ?_)
  · have e : 0 < bond w (base w+1) := by linarith only [right h,small h]
    exact (pos_of_mul_pos_right e hp.le).le
  · rw [Nat.add_sub_cancel]
    exact sub_neg.mp (lt_of_not_ge b)

theorem distance (h : 500 ≤ center w) : |(first w:ℝ) - center w| ≤ 1 := by
  rcases round h with e | e <;> rw [e,abs_le] <;> push_cast <;> rw [base_frac] <;>
    constructor <;> linarith [Int.fract_nonneg (center w), Int.fract_lt_one (center w)]

end Dipolar.BondRounding
