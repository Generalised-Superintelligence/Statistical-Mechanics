module

public import Dipolar.LocalLoss
public import Dipolar.AdjacentPeriod

/-!
# Local tests for widths one and two

The quadratic angular penalty at the first crossing is degenerate at
one endpoint. Spin quantization removes the degeneracy. On a flat array
the centered equation has coefficients 1,2,2,2,1. Its endpoint spins
must agree and every block of four spins is balanced.
-/

@[expose] public section
noncomputable section
open Function MeasureTheory Finset
open Dipolar.Stationary Dipolar.AxialSum Dipolar.StripeGeometry
open Dipolar.AdjacentPeriod Dipolar.Neighbours Dipolar.LocalTriangle
open Dipolar.PlaneKernel (Site)
open Dipolar.Board (coord)
open Dipolar.Corners (east north)
open Dipolar.FilterMoments (defect)

namespace Dipolar.FirstLoss

def cost (x : Config) := defect x + W x ^ 2

@[fun_prop] theorem cont : Continuous cost := by unfold cost; fun_prop

theorem nn (x : Config) : 0 ≤ cost x := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem estimate (μ : Measure Config) [IsProbabilityMeasure μ] (inv : Invariant μ) :
    (∫ x, cost x ∂μ) ≤ 16000 * LocalLoss.gap 1 μ := by
  have a : FirstTransition.range (FirstBand.s 1) := by norm_num [FirstTransition.range]
  have b : FirstTransition.allowed 0 := by norm_num [FirstTransition.allowed]
  have t := FirstTransition.coercive inv a b
  rw [FirstBand.index,ite_eq_left le_rfl] at t
  have n := integral_nonneg (μ := μ) (f := fun x => W x ^ 2) (fun x => sq_nonneg _)
  unfold cost LocalLoss.gap
  rw [Corners.add] <;> try fun_prop
  linarith only [n,t]

variable {x : Config} {v : Bool}

theorem equation (p : profile v x) (t : ℤ) :
    16 * W (shift (along v t) x) =
      word v x (t-2) + 2*word v x (t-1) + 2*word v x t +
        2*word v x (t+1) + word v x (t+2) := by
  simp only [W,localQ,Q,shift_add,spin_shift,zero_add,read p,coord_add,coord_along]
  have a : (1:ℤ)+1 = 2 := by decide
  have b : (-1:ℤ)+ -1 = -2 := by decide
  cases v <;> norm_num [east,north,coord,sub_eq_add_neg,
    add_comm,add_left_comm,add_assoc,← a,← b] <;> ring

theorem balanced (x : Config) (v : Bool) (t : ℤ)
    (e : word v x (t-2) + 2*word v x (t-1) + 2*word v x t +
      2*word v x (t+1) + word v x (t+2) = 0) :
    word v x (t-1) + word v x t + word v x (t+1) + word v x (t+2) = 0 := by
  unfold word spin at e ⊢
  split_ifs at e ⊢ <;> norm_num at *

theorem four (p : profile v x) (z : ∀ i, W (shift i x) = 0) (t : ℤ) :
    word v x t + word v x (t+1) + word v x (t+2) + word v x (t+3) = 0 := by
  have u := balanced x v (t+1) (by rw [← equation p,z,mul_zero])
  rw [add_sub_cancel_right,add_assoc t 1 1,add_assoc t 1 2] at u
  norm_num at u
  exact u

theorem triangle (a b c d : ℤ) (e : word v x a + word v x b + word v x c + word v x d = 0) :
    1 + word v x a * word v x b + word v x a * word v x c + word v x b * word v x c = 0 := by
  have s (t : ℤ) : word v x t ^ 2 = 1 := by rw [word,sq,spin_sq]
  have r : word v x a + word v x b + word v x c = -word v x d := by linarith only [e]
  have q := congrArg (fun y : ℝ => y^2) r
  nlinarith only [q,s a,s b,s c,s d]

theorem planar_zero (p : profile v x) (z : ∀ i, W (shift i x) = 0) :
    planar 1 1 x = 0 := by
  have a := four p z 0
  have b := four p z (-3)
  norm_num at a b
  have g := triangle 0 1 2 3 a
  have f := triangle (v:=v) (x:=x) 0 (-2) (-1) (-3) (by linarith only [b])
  simp only [planar,test,read p]
  cases v <;> norm_num [coord] at * <;> linarith only [g,f]

theorem local_zero (p : profile v x) (z : ∀ i, W (shift i x) = 0) :
    localCost 1 x = 0 := by
  have a : HermiteWeights.short 1 = {1} := by decide
  have b : HermiteWeights.long 1 = {2} := by decide
  have c : TriangleLift.split 1 2 = 1 := by decide
  have d : TriangleLift.small (TriangleLift.split 1) 2 = 1 := by decide
  simp [localCost,TriangleLift.balance,a,b,c,d,axial_one,planar_zero p z]

theorem include_test (g : ∀ i, cost (shift i x) = 0) : LocalLoss.cost 1 x = 0 := by
  have t (i : Site) : D (spin 0) (shift i x) = 0 ∧ W (shift i x) = 0 := by
    have y := g i
    rw [cost,defect,add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)] at y
    simpa using y
  obtain ⟨v,p⟩ : ∃ v, profile v x := by
    rcases StripeGeometry.split (x:=x) (fun i => (t i).1) with y|y
    · exact ⟨false,y⟩
    · exact ⟨true,y⟩
  have r := fun i => (t i).2
  refine LocalLoss.zero.mpr ⟨by simpa only [shift_zero] using (t 0).1,?_,local_zero p r⟩
  have k := detect p 1 0
  have z := four p r 0
  rw [show along v 0 = 0 by cases v <;> rfl,shift_zero] at k
  norm_num at k z
  linarith only [k,z]

end Dipolar.FirstLoss
