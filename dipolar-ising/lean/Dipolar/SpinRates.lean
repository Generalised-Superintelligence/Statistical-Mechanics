module

public import Dipolar.ThermalInput

/-!
# All scalar tests and the isolated-contour estimate at low temperature
-/

@[expose] public section
noncomputable section
open Filter Topology Dipolar.PlaneKernel Dipolar.SpinCutoff Dipolar.LabelSlope
open Dipolar.ThermalInput Dipolar.CellHamiltonian Dipolar.HeatKernels
open Dipolar.StripStep
open Dipolar.BoundaryBudget (mass)
open Thermal.FillingCode Thermal.Crossing
open scoped Classical

namespace Dipolar.SpinRates

variable {A : OrbitPair} (c : A.Setup) {β : ℝ}

def error (β : ℝ) := budget (alphabet c) (β*price c)

theorem tends : Tendsto (error c) atTop (𝓝 0) := StripCooling.small (positive c) _

theorem exponential : ∀ᶠ β in atTop, error c β ≤ Real.exp (-(β*(price c/2))) :=
  StripCooling.exponential (positive c) _

theorem rare : ∀ᶠ β : ℝ in atTop, ratio (alphabet c) (β*price c) < 1 :=
  (StripCooling.rare (positive c) _).eventually (gt_mem_nhds zero_lt_one)

theorem nn (d : ratio (alphabet c) (β*price c) < 1) : 0 ≤ error c β := by
  unfold error budget Thermal.ShapeSum.amount
  have a := base c
  unfold ratio at d
  exact mul_nonneg (by positivity) (inv_nonneg.mpr (sub_nonneg.mpr d.le))

theorem small : ∀ᶠ β in atTop, 16*error c β < A.gap := by
  have a := (tends c).const_mul 16
  rw [mul_zero] at a
  exact a.eventually (gt_mem_nhds c.data.sep)

theorem room : ∀ᶠ β : ℝ in atTop,
    (2+3*mass (atTemp β (slow c)+atTemp β (fast c)))*error c β ≤ 1 := by
  have f := StripCooling.affine (positive c) (alphabet c) 2 (3*mass (slow c+fast c))
  filter_upwards [f.eventually (gt_mem_nhds zero_lt_one)] with β h
  rw [combine,total,show 3*(β*mass (slow c+fast c)) = β*(3*mass (slow c+fast c)) by ring]
  exact h.le

theorem rates : ∀ᶠ β in atTop, ∀ b : 0 ≤ β, Rates (CellTest.data (tables c b)) := by
  have f := StripCooling.boundary (positive c) (alphabet c) c.n (c.n+1)
    (slow c) (fast c) (localCost c) (slopeCost c)
  have g := ((tends c).const_mul 4).mul_const (slopeCost c)
  rw [mul_zero,zero_mul] at g
  filter_upwards [rare c,((tends c).const_mul 8).eventually
      (gt_mem_nhds (by norm_num : (8:ℝ)*0 < 1)),g.eventually (gt_mem_nhds zero_lt_one),
    f.eventually (gt_mem_nhds zero_lt_one),
    (StripCooling.linear (positive c)).eventually (eventually_ge_atTop (40+2*slopeCost c))]
    with β r s u v e
  intro b
  refine ⟨zero_le_one.trans (slope_one c),?_,u.le,nn c r,zero_le_one,?_,v.le,Nat.succ_pos _⟩
  · change 8*error c β ≤ 1
    exact s.le
  · change β*price c + 1*40 + 2*slopeCost c ≤ 2*(β*price c)
    linarith only [e]

theorem slack : ∀ᶠ β : ℝ in atTop,
    (2*(β*price c)+10*slopeCost c) * area c +
      mass (atTemp β (slow c)+atTemp β (fast c)) ≤ β*c.κ := by
  filter_upwards [eventually_ge_atTop (0:ℝ),
    (StripCooling.linear (positive c)).eventually (eventually_ge_atTop (5*slopeCost c))]
    with β b e
  rw [combine,total]
  have w : mass (slow c+fast c) < c.κ/2 := c.tail
  have k := mul_le_mul_of_nonneg_right e (area_pos c).le
  linarith only [k,mul_le_mul_of_nonneg_left w.le b,congrArg (β * ·) (rate_eq c)]

theorem bare : ∀ᶠ β in atTop, ∀ (_ : 0 < β) (q : A.Label) Q n,
    ∀ g : OuterTile.Tile (cells c) q Q n, BareShape.bare g → ∀ f,
    StaticField.allowed PeriodMark.Mark.scalar (atTemp β (slow c)) (atTemp β (fast c))
      (OuterTile.box g) f →
    CellScore.score (weights c β 0) q g.x (OuterTile.box g) f ≤
      -(2*(β*price c) + 10*slopeCost c)*g.S.card := by
  filter_upwards [slack c] with β e
  intro b q Q n g h f k
  have y := positive c
  have u := slope_one c
  exact WindowCost.bare c.data.closed c.small c.le (BinaryEnergy.at_tie c b) c.defect
    (fields c b.le 0) (localized c β 0) b.le (by positivity) e g h k

end Dipolar.SpinRates
