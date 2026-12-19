module

public import Dipolar.LocalTranslation
public import Dipolar.SmallMarks

/-!
# An independently translated local penalty at each narrow crossing
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary
open Dipolar.LocalTranslation (Covers move)
open Dipolar.LocalTriangle (test change planar localCost)
open Dipolar.MixedTile (tile)
open Dipolar.SmallScan (corner ax bx cx edge inner)
open Dipolar.EdgeIntervals (unit)
open Dipolar.SmallMarks (grid Candidate)
open Dipolar.Stencil (weights)
open Dipolar.FiniteWeights
open Dipolar.HermiteWeights (H long)
open scoped Classical
namespace Dipolar.SmallPrice

def squares (h : ℕ) (x : Config) :=
  (corner h:ℝ) * tile 1 1 x + (edge h:ℝ) * (tile 1 2 x + tile 2 1 x) +
    (inner h:ℝ) * tile 2 2 x +
    if h = 5 then 61440 * (tile 3 1 x + tile 1 3 x) + 8534 * (tile 3 2 x + tile 2 3 x)
    else 0

def line (i : ℕ) (x : Config) :=
  test (-1) (1,0) ((i:ℤ)+1,0) (shift (-((i:ℤ)+1),0) x) +
    test (-1) (0,1) (0,(i:ℤ)+1) x

def pair (i : ℕ) (x : Config) :=
  (test 1 (1,(i:ℤ)+1) ((i:ℤ)+1,1) (shift (-((i:ℤ)+1),0) x) +
    test 1 (1,-((i:ℤ)+1)) ((i:ℤ)+1,-1) (shift (-((i:ℤ)+1),(i:ℤ)+1) x)) / 2

def angle (i : ℕ) (x : Config) := planar 1 i x

def total (h : ℕ) (f g : ℕ → Config → ℝ) (x : Config) :=
  (ax h:ℝ)/4 * f 1 x + (bx h:ℝ)/4 * f 2 x + (cx h:ℝ)/4 * f 3 x +
    if h = 3 then 54148 * g 3 x else if h = 4 then 35866 * g 4 x else 0

def price (h : ℕ) (x : Config) := total h line pair x + squares h x

theorem align (i : ℕ) : Covers (line i) (change i) := by
  exact (move (LocalTriangle.test_nn (.inr rfl) (1,0) ((i:ℤ)+1,0)) (-((i:ℤ)+1),0)).add
    (LocalTranslation.refl (LocalTriangle.test_nn (.inr rfl) (0,1) (0,(i:ℤ)+1)))

theorem match_pair (i : ℕ) : Covers (pair i) (angle i) := by
  have p := move (LocalTriangle.test_nn (.inl rfl) (1,(i:ℤ)+1) ((i:ℤ)+1,1)) (-((i:ℤ)+1),0)
  have q := move (LocalTriangle.test_nn (.inl rfl) (1,-((i:ℤ)+1)) ((i:ℤ)+1,-1))
    (-((i:ℤ)+1),(i:ℤ)+1)
  unfold pair angle
  simpa only [planar,Nat.cast_one,add_comm 1 (i:ℤ),one_div,inv_mul_eq_div] using
    (p.add q).scale (show (0:ℝ) ≤ 1/2 by norm_num)

theorem relocate (h : ℕ) : Covers (total h line pair) (total h change angle) := by
  unfold total
  refine ((((align 1).scale (t:=(ax h:ℝ)/4) (by positivity)).add
    ((align 2).scale (by positivity))).add ((align 3).scale (by positivity))).add ?_
  by_cases a : h = 3
  · simp only [ite_eq_left a]
    exact (match_pair 3).scale (by norm_num)
  by_cases b : h = 4
  · simp only [ite_eq_right a,ite_eq_left b]
    exact (match_pair 4).scale (by norm_num)
  simp only [ite_eq_right a,ite_eq_right b]
  exact LocalTranslation.refl fun _ => le_rfl

theorem mixed {h : ℕ} (p : 3 ≤ h) (q : h ≤ 5) (x : Config) :
    squares h x ≤ unit * MixedBudget.signal (weights (grid h)) x := by
  interval_cases h <;>
    norm_num [squares,corner,edge,SmallScan.inner,unit,MixedBudget.signal,MixedBudget.total,grid,
      weights,Stencil.c,Stencil3.grid3,Stencil4.grid4,Stencil5.grid5,sum_range_succ] <;>
    linarith only [MixedTile.nonneg 1 4 x,MixedTile.nonneg 4 1 x]

end Dipolar.SmallPrice
