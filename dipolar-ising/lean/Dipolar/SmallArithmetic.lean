module

public import Dipolar.SmallOverlap
public import Dipolar.SmallShapes

/-!
# The constant and linear terms for all surviving shapes
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary
open Dipolar.OrdinaryTie (phase)
open Dipolar.PatternTable (run)
open Dipolar.RectangleFlip (boxAt)
open Dipolar.FirstBand (s)
open Dipolar.OpenHamiltonian (coupling nearest)
open Dipolar.FlipEnergy (link)
open Dipolar.RunEnergy (expense)
open Dipolar.ExactPowers (down scale)
open Dipolar.StripLinks (distance radial)
open Dipolar.SecondReading (residue)
open Dipolar.SmallField (base ceiling rate)
open scoped Classical
open Dipolar.SmallOverlap (common slope loss)
open Dipolar.SmallMarks (Candidate)
open Dipolar.SmallShapes (block)
open Dipolar.SmallScan (limit)
namespace Dipolar.SmallArithmetic

def cutoff (h : ℕ) : ℤ := (limit h:ℤ)*1000
def start (h j : ℕ) := base h - 4 * ∑ i ∈ range j, loss h (j-i)
def cost (h w j : ℕ) := rate h w j + 4 * ∑ i ∈ range j, slope h (j-i)

variable {h w v : ℕ} {A : Finset Site}

theorem strict (c : Candidate h w A) :
    (scale:ℝ)*expense w (s h) A < (cutoff h:ℝ) := by
  have t := (mul_le_mul_of_nonneg_left c.cheap Stencil.positive.le).trans_lt
    (SmallExchange.cutoff c.lo c.hi)
  norm_num [scale,cutoff,EdgeIntervals.unit] at t ⊢
  linarith only [t]

theorem split (p : 3 ≤ h) (q : h ≤ 5) :
    cutoff h ≤ 2*base h - 4440000000 := by
  interval_cases h <;> decide

theorem pair (p : 3 ≤ h) (q : h ≤ 5) (k : w = h ∨ w = h+1) (v : ℕ)
    (e : v = 0 ∨ v+2 = w) :
    cutoff h ≤ 2*base h - 4*loss h 1 ∧
      0 ≤ rate h w v + rate h w (v+1) + 4*slope h 1 := by
  have g : v = 0 ∨ v = w-2 := by omega
  rcases g with rfl|rfl <;> interval_cases h <;> rcases k with rfl|rfl <;> decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1500000 in
theorem band (p : 3 ≤ h) (q : h ≤ 5) (k : w = h ∨ w = h+1) :
    cutoff h ≤ ∑ j ∈ range w, start h j ∧ 0 ≤ ∑ j ∈ range w, cost h w j := by
  interval_cases h <;> rcases k with rfl|rfl <;> decide +kernel

theorem spin_step {x : ℤ} {j : ℕ} (a : residue w x + j < w) :
    run w (x+j) = run w x ∧ residue w (x+j) = residue w x + j := by
  have p : 0 < w := by omega
  have r := Int.emod_nonneg x (by omega : (w:ℤ) ≠ 0)
  unfold residue at a ⊢
  constructor
  · rw [add_comm,WallProfile.offset p,Int.ediv_eq_zero_of_lt (by omega) (by omega),
      SpectralGap.sign_zero,one_mul]
  rw [Int.add_emod,Int.emod_eq_of_lt (show (0:ℤ) ≤ j by omega) (by omega : (j:ℤ)<w),
    Int.emod_eq_of_lt (by omega) (by omega)]
  omega

end Dipolar.SmallArithmetic
