module

public import Dipolar.TangentLimit
public import Thermal.ExpClose

/-!
# Convexity and derivative bounds from a perimeter count
-/

@[expose] public section
noncomputable section
open Finset Real Filter Topology Dipolar.PlaneKernel Dipolar.EdgeBoundary
open Dipolar.GibbsStability Dipolar.SpinCutoff Dipolar.ThermalInput
open Dipolar.LabelSlope Dipolar.CellHamiltonian Dipolar.UniformDeletion
open Dipolar.CellInsertion Dipolar.OuterTile Dipolar.SpinWindow
open Dipolar.ThermalDisplacement
open Dipolar.BoundaryBudget (mass)
open Thermal Thermal.HullGas Thermal.HullBounds Thermal.FillingCode
open scoped Classical
open Dipolar.CellVariation (gas)
open Dipolar.CellTest
open Thermal.WeightedLevels
open Dipolar.CellTangent Thermal.ReflectedSecant
open Thermal.ExpClose
namespace Dipolar.LevelConvexity

variable {m : ℕ} {O : OrbitPair} {c : O.Setup} {q q₀ q₁ : O.Label}
variable {β γ α A X Y r b P Q : ℝ} {w F G : ℝ → ℝ}

variable (f : EnergyList.Data c q A Y F)
include f

theorem convex : ConvexOn ℝ (Set.Ioi 0) F := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy a b p l u
  have w : 0 < a*x + b*y := (convex_Ioi (0:ℝ)) hx hy p l u
  simp only [smul_eq_mul]
  obtain ⟨_,C,v⟩ := f.counted
  rw [← sub_nonpos]
  refine BulkLimit.vanishing (c := (1+a+b)*C) (fun D => ?_)
  obtain ⟨S,_,_,t⟩ := v D
  have k : tally c S (a*x+b*y) ≤ a*tally c S x + b*tally c S y := by
    unfold tally
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    have h := convexOn_exp.2 (Set.mem_univ (-(x*energy c g))) (Set.mem_univ (-(y*energy c g))) p l u
    simp only [smul_eq_mul] at h
    exact le_trans (le_of_eq (congrArg exp (by ring))) h
  unfold tally at k
  linarith only [k,(abs_le.mp (t _ w)).1,mul_le_mul_of_nonneg_left (abs_le.mp (t x hx)).2 p,
    mul_le_mul_of_nonneg_left (abs_le.mp (t y hy)).2 l]

theorem bounded (p : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 1 < β → ∀ d, HasDerivAt F d β →
      |d| ≤ C * exp (-(β*A)) := by
  obtain ⟨N,u,s⟩ := f.growth
  refine ⟨N*exp A, by positivity, fun β o d h => ?_⟩
  have v : 0 < β := zero_lt_one.trans o
  have j : 0 < β-1 := sub_pos.mpr o
  have k : 0 < β+1 := by positivity
  have r : F (β-1) ≤ N*exp A*exp (-(β*A)) :=
    (s _ j).2.trans_eq (by rw [mul_assoc, ← exp_add]; congr 2; ring)
  have t : F (β+1) ≤ N*exp A*exp (-(β*A)) := by
    refine (s _ k).2.trans ?_
    rw [mul_assoc, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [p])) u
  have a := (convex f).slope_le_of_hasDerivAt j v (by linarith only) h
  have b := (convex f).le_slope_of_hasDerivAt v k (by linarith only) h
  rw [slope_def_field, sub_sub_cancel, div_one] at a
  rw [slope_def_field, add_sub_cancel_left, div_one] at b
  exact abs_le.mpr ⟨by linarith only [a,r,(s _ v).1],by linarith only [b,t,(s _ v).1]⟩

end Dipolar.LevelConvexity
