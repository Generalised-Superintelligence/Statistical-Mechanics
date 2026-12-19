module

public import Dipolar.SmallArithmetic

/-!
# Summing the interaction bound over a full band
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
open Dipolar.SmallArithmetic (cutoff spin_step start cost)
namespace Dipolar.SmallBlock

variable {h w j r : ℕ} {x y : ℤ} {A : Finset Site}

theorem separate (x y : ℤ) (r j : ℕ) :
    Disjoint (block x y r j) (boxAt (x+j,y) 1 r) := by
  rw [disjoint_left]
  intro p u v
  obtain ⟨i,e,g⟩ := mem_biUnion.mp u
  exact disjoint_left.mp (SecondOrdered.separate
    (show x+i ≠ x+j by have := mem_range.mp e;omega) ..) g v

theorem columns (x y : ℤ) (r j : ℕ) (f : Site → ℝ) :
    (∑ p ∈ block x y r j, f p) =
      ∑ i ∈ range j, ∑ p ∈ boxAt (x+i,y) 1 r, f p := by
  refine sum_biUnion ?_
  intro a _ b _ e
  exact SecondOrdered.separate (show x+a ≠ x+b by omega) ..

theorem next (x y : ℤ) (r j : ℕ) :
    block x y r (j+1) = block x y r j ∪ boxAt (x+j,y) 1 r := by
  rw [block,range_add_one,biUnion_insert,union_comm]
  rfl

theorem interactions (p : 3 ≤ h) (q : h ≤ 5)
    (a : residue w x = 0) (e : j < w) (y : ℤ) (r : ℕ) :
    (r:ℝ)*(∑ i ∈ range j, (slope h (j-i):ℝ)) - ∑ i ∈ range j, (loss h (j-i):ℝ) ≤
      scale * ∑ b ∈ block x y r j, ∑ c ∈ boxAt (x+j,y) 1 r, link (phase w) (s h) b c := by
  rw [columns,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i t => ?_
  have b := mem_range.mp t
  have l := (spin_step (show residue w x + i < w by omega)).1
  have m := (spin_step (show residue w x + j < w by omega)).1
  have d := SmallOverlap.contact p q (by omega : 0 < w) (by omega : 1 ≤ j-i)
    (by omega) (m.trans l.symm) y y r r
  simpa only [SmallOverlap.self,Int.cast_sub,Int.cast_mul,Int.cast_natCast] using d

theorem subtotal (p : 3 ≤ h) (q : h ≤ 5) (k : w = h ∨ w = h+1)
    (a : residue w x = 0) (e : j ≤ w) (y : ℤ) (u : 0 < r) :
    (∑ i ∈ range j, (start h i:ℝ)) + r * (∑ i ∈ range j, (cost h w i:ℝ)) ≤
      scale * expense w (s h) (block x y r j) := by
  induction j with
  | zero => simp [block,expense]
  | succ j ih =>
    have l := SmallField.affine p q k (x+j) y u
    rw [(spin_step (show residue w x + j < w by omega)).2,a,zero_add] at l
    have m := interactions p q a (by omega : j < w) y r
    rw [next,RunEnergy.union (separate ..),sum_range_succ,sum_range_succ,
      SmallArithmetic.start,SmallArithmetic.cost]
    push_cast
    linarith only [ih (by omega),l,m]

theorem exclude (c : Candidate h w A) (g : SmallShapes.full w A) : False := by
  obtain ⟨x,y,r,a,u,rfl⟩ := g
  obtain ⟨d,e⟩ := SmallArithmetic.band c.lo c.hi c.width
  refine (SmallArithmetic.strict c).not_ge (le_trans ?_ (subtotal c.lo c.hi c.width a le_rfl y u))
  have b := (Int.cast_le (R:=ℝ)).mpr d
  have m := Int.cast_nonneg (R:=ℝ) e
  rw [Int.cast_sum] at b m
  exact b.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) m))

end Dipolar.SmallBlock
