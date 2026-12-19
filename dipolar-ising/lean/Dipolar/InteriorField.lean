module

public import Dipolar.MediumExchange
public import Dipolar.LargeExchange

/-!
# Comparing a column in the interior with one at a wall

For small widths it suffices to keep the loss at the first w+1
displacements. Every discarded term has the same sign.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip (reversal boxAt)
open Dipolar.RunSeries (line)
open Dipolar.RunSite (price)
open Dipolar.StaggeredSelection (zetaThree cube)
open Dipolar.OrdinaryTie (phase read)
open Dipolar.WallProfile (wall)
open Dipolar.FlipEnergy (link)
open Dipolar.OpenHamiltonian (coupling)
open scoped Classical
open Dipolar.RunEnergy (expense U)
open Dipolar.RunEnergy (tail)
open Filter Topology
open Dipolar.RunLength (first E lengths)
open Dipolar.FirstBand (s)
open Dipolar.Periodization (kernel)
open Dipolar.HarmonicLine (K)
open Dipolar.RunSeries (total field)
open Dipolar.WallProfile (bond)
namespace Dipolar.InteriorField

def discount (w : ℕ) (i : ℤ) :=
  ∑ k ∈ range (w+1), 2/((k:ℝ)+1)^2 * (1-bond w i (k+1))

variable {i j : ℤ} {w h : ℕ}

theorem cheap (w : ℕ) (i : ℤ) : total w i ≤ K 1 := by
  rw [HarmonicLine.total]
  apply (RunSeries.absolute w i).tsum_le_tsum _ (KernelBounds.kernel_sum false)
  intro n
  exact mul_le_of_le_one_right (KernelBounds.kernel_pos false n).le
    ((Real.le_norm_self _).trans (WallProfile.bound _ _ _))

theorem benefit (w : ℕ) (i : ℤ) : discount w i ≤ K 1 - total w i := by
  rw [HarmonicLine.total,RunSeries.total,
    ← (KernelBounds.kernel_sum false).tsum_sub (RunSeries.absolute w i)]
  have g := (KernelBounds.kernel_sum false).sub (RunSeries.absolute w i)
  have q (n : ℕ) : 0 ≤ 1-bond w i (n+1) :=
    sub_nonneg.mpr ((Real.le_norm_self _).trans (WallProfile.bound _ _ _))
  refine le_trans ?_ (g.sum_le_tsum (range (w+1)) ?_)
  · apply sum_le_sum
    intro n _
    have k := mul_nonneg (FieldTail.residual n).1 (q n)
    linarith only [k]
  · intro n _
    linarith only [mul_nonneg (KernelBounds.kernel_pos false n).le (q n)]

theorem residue (a : 0 < w) (i : ℤ) : discount w i = discount w (i%w) := by
  apply sum_congr rfl
  intro k _
  congr 2
  have e (x l : ℤ) : bond w x l =
      (SpectralGap.sign ((l+x%(w:ℤ))/(w:ℤ)) + SpectralGap.sign ((-l+x%(w:ℤ))/(w:ℤ)))/2 := by
    rw [bond,WallProfile.offset a,WallProfile.offset a]
    linear_combination (SpectralGap.sign ((l+x%(w:ℤ))/(w:ℤ)) +
      SpectralGap.sign ((-l+x%(w:ℤ))/(w:ℤ)))/2 * WallProfile.square w x
  rw [e,e,Int.emod_emod]

theorem position (a : 2 ≤ w) (u : ¬ wall w i) : 1 ≤ i%w ∧ i%w ≤ (w:ℤ)-2 := by
  have t := Int.emod_nonneg i (by omega : (w:ℤ) ≠ 0)
  have r := Int.emod_lt_of_pos i (by omega : (0:ℤ) < w)
  unfold wall WallProfile.right at u
  omega

theorem small (a : 2 ≤ w) (b : w ≤ 6) (u : ¬ wall w i) :
    total w i < (if w = 3 then 163/100 else if w = 4 then 2 else 5/2) := by
  have r := position a u
  have g := benefit w i
  rw [residue (by omega)] at g
  generalize i % (w:ℤ) = j at r g
  have m : 3 ≤ w := by omega
  suffices t : (331494/100000:ℝ) - (if w = 3 then 163/100 else if w = 4 then 2 else 5/2)
      ≤ discount w j by linarith only [HarmonicBounds.one.2,g,t]
  interval_cases w <;> norm_num at r <;> obtain ⟨l,z⟩ := r <;> interval_cases j <;>
    norm_num [discount,sum_range_succ,bond,PatternTable.run]

theorem decreases {v : ℕ} (a : 0 < v) (b : v ≤ w) : line w ≤ line v := by
  induction w,b using Nat.le_induction with
  | base => exact le_rfl
  | succ w p ih => exact (RunSeries.decrease (a.trans_le p)).le.trans ih

theorem four : line 4 ≤ 412/1000 := by
  rw [HarmonicLine.line (by decide : 0 < 4)]
  have l := HarmonicBounds.enclosure (by decide : 0 < 4)
  have u := HarmonicBounds.enclosure (by decide : 0 < 8)
  norm_num [HarmonicBounds.err] at l u ⊢
  linarith only [l,u]

theorem seven : line 7 ≤ 135/1000 := by
  rw [HarmonicLine.line (by decide : 0 < 7)]
  have l := HarmonicBounds.enclosure (by decide : 0 < 7)
  have u := HarmonicBounds.enclosure (by decide : 0 < 14)
  norm_num [HarmonicBounds.err] at l u ⊢
  linarith only [l,u]

theorem next (a : w = 2 ∨ w = 3) (u : ¬ wall w i) :
    1 < field w i (s 2) - line w := by
  have b : 2 ≤ w := by omega
  have r := position b u
  have e : w = 3 := by omega
  subst w
  have g := small b (by decide) u
  norm_num at g
  rw [RunSeries.field,WallProfile.interior (by decide) u,mul_one]
  linarith only [g,ExchangeTwo.bounds,HarmonicBounds.three]

theorem margin (a : 3 ≤ h) (b : w = h ∨ w = h+1) (u : ¬ wall w i) :
    26/10 < field w i (s h) - line w := by
  have t : 3 ≤ w := by omega
  rw [RunSeries.field,WallProfile.interior (by omega : 0 < w) u,mul_one]
  by_cases m : w ≤ 6
  · have g := small (by omega) m u
    have d := ExchangeTest.monotone.monotone a
    rcases (show w = 3 ∨ w = 4 ∨ 5 ≤ w by omega) with rfl|rfl|l
    · norm_num at g
      linarith only [g,MediumExchange.bound3,d,HarmonicBounds.three]
    · norm_num at g
      linarith only [g,MediumExchange.bound3,d,four]
    · rw [ite_eq_right (by omega : w ≠ 3),ite_eq_right (by omega : w ≠ 4)] at g
      have v := (decreases (by decide : 0 < 4) (by omega : 4 ≤ w)).trans four
      linarith only [g,v,MediumExchange.bound4,ExchangeTest.monotone.monotone (by omega : 4 ≤ h)]
  · have v := (decreases (by decide : 0 < 7) (by omega : 7 ≤ w)).trans seven
    linarith only [v,cheap w i,HarmonicBounds.one,LargeExchange.bound6,
      ExchangeTest.monotone.monotone (by omega : 6 ≤ h)]

end Dipolar.InteriorField
