module

public import Dipolar.SecondOrdered

/-!
# A lower bound for every surviving two-column rectangle
-/

@[expose] public section
open Dipolar.SecondLevels (Span flag height bit)
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary
open Dipolar.OrdinaryTie (phase)
open Dipolar.PatternTable (run)
open Dipolar.RectangleFlip (boxAt)
open Dipolar.FirstBand (s)
open Dipolar.OpenHamiltonian (coupling exchange nearest)
open Dipolar.FlipEnergy (link)
open Dipolar.RunEnergy (expense U)
open Dipolar.SecondShapes (slab narrow wide)
open scoped Classical
open Dipolar.ExactPowers (power down scale)
open Dipolar.SecondOrdered (forward separate)
open Dipolar.StripLinks (distance radial)
namespace Dipolar.SecondRectangle

def quoteLink (k : ℤ) : ℤ := if k = 0 then -1172700000 else down (1+k.natAbs^2)
def credit (r : ℕ) : ℤ := ∑ i ∈ range r, ∑ j ∈ range r, quoteLink ((j:ℤ)-i)

variable {x : ℤ}

theorem up (p : x%2 = 0) (y : ℤ) (i j : ℕ) :
    (quoteLink ((j:ℤ)-i) : ℝ) ≤
      scale * link (phase 2) (s 2) (x,y+i) (x+1,y+j) := by
  have e : run 2 (x+1) = run 2 x := by
    norm_num [run]
    split_ifs <;> norm_num <;> omega
  rw [link,OrdinaryTie.read (by decide : 0 < 2),OrdinaryTie.read (by decide : 0 < 2),
    e,WallProfile.square,mul_one,Prod.mk_sub_mk,add_sub_cancel_left,
    add_sub_add_left_eq_sub,coupling,exchange]
  have r : distance (1,(j:ℤ)-i) = 1+((j:ℤ)-i).natAbs^2 := by norm_num [distance]
  rw [quoteLink]
  by_cases t : (j:ℤ)-i = 0
  · norm_num [t,nearest,interaction,radiusSq,scale]
    linarith only [ExchangeTwo.bounds]
  have m : 0 < ((j:ℤ)-i).natAbs := Int.natAbs_pos.mpr t
  have g : radiusSq (1,(j:ℤ)-i) ≠ 1 := by
    rw [← radial,r]
    exact ne_of_gt (by exact_mod_cast (show (1:ℕ)<1+((j:ℤ)-i).natAbs^2 by
      exact lt_add_of_pos_right _ (by positivity)))
  rw [ite_eq_right t,ite_eq_right (mt (nearest _).mp g),sub_zero,Int.cast_natCast,
    ← r,interaction,← radial]
  exact (ExactPowers.enclosure _).1

theorem benefit (p : x%2 = 0) (y : ℤ) (r : ℕ) :
    (credit r : ℝ) ≤ scale *
      (∑ i ∈ boxAt (x,y) 1 r, ∑ j ∈ boxAt (x+1,y) 1 r, link (phase 2) (s 2) i j) := by
  simp only [credit,Int.cast_sum,forward,mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => up p y i j

theorem edge (x y : ℤ) {r : ℕ} (t : 0 < r) :
    expense 2 (s 2) (boxAt (x,y) 1 r) = U 2 (s 2) r := by
  apply RunEnergy.edge le_rfl _ t
  norm_num [WallProfile.wall,WallProfile.right]
  omega

theorem credit_floor (r : ℕ) (t : 0 < r) (b : r ≤ 3) :
    (if r = 1 then -1172700000 else if r = 2 then -1638400000 else -1925100000) ≤ credit r := by
  interval_cases r <;> decide +kernel

theorem value (p : x%2 = 0) (y : ℤ) {r : ℕ} (t : 0 < r) (b : r ≤ 3) :
    610/100 < expense 2 (s 2) (slab x y r) := by
  have u := benefit p y r
  have d := credit_floor r t b
  have k := (Int.cast_le (R:=ℝ)).mpr d
  rw [slab,RunEnergy.union (separate (by omega) ..),edge _ _ t,edge _ _ t]
  interval_cases r <;>
    norm_num [scale,U,RunEnergy.tail,StaggeredSelection.cube,
      sum_range_succ] at u k ⊢ <;>
    linarith only [k,u,ExchangeTwo.bounds,CubeBounds.enclosure,HarmonicBounds.two]

end Dipolar.SecondRectangle
