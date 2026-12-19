module

public import Dipolar.LevelDensity
public import Dipolar.ThermalArc
public import Thermal.Arrhenius

/-!
# Exponential accuracy at a fixed activity cutoff
-/

@[expose] public section
noncomputable section
open Finset Real Filter Topology Dipolar.PlaneKernel Dipolar.EdgeBoundary
open Dipolar.GibbsStability Dipolar.SpinCutoff Dipolar.ThermalInput
open Dipolar.LabelSlope Dipolar.CellHamiltonian Dipolar.UniformDeletion
open Dipolar.LevelDensity Dipolar.CellInsertion Dipolar.ThermalArc
open Thermal Thermal.FillingCode Thermal.FirstLevel Thermal.Arrhenius
open scoped Classical
open Dipolar.BoundaryBudget (mass)
namespace Dipolar.ActivityCooling

variable {m : ℕ} {O : OrbitPair} {A γ α β a : ℝ} (c : O.Setup)

def drift (c : O.Setup) (m : ℕ) (β : ℝ) :=
  slack m (SpinRates.error c β) (β*mass (slow c+fast c)) (slopeCost c * (8*SpinRates.error c β))

theorem identity (b : 0 ≤ β) :
    offset (tables c b) m = drift c m β := by
  unfold CellInsertion.offset
  change slack m _ (mass (HeatKernels.atTemp β (slow c)+HeatKernels.atTemp β (fast c))) _ = _
  rw [HeatKernels.combine,HeatKernels.total]
  rfl

theorem drift_nn (b : 0 ≤ β) (u : ratio (alphabet c) (β*price c) < 1) :
    0 ≤ drift c m β := by
  have n := SpinRates.nn c u
  have v := zero_le_one.trans (slope_one c)
  have i : 0 ≤ mass (slow c+fast c) :=
    BoundaryBudget.positive (MarkEnvelope.total O.R c.n c.B)
  unfold drift slack ActivityWindow.width
  positivity

theorem drift_bound (m : ℕ) :
    ∀ᶠ β in atTop, drift c m β ≤ exp (-(β*(price c/4))) := by
  let g := mass (slow c+fast c)
  let x : ℝ := 2+(2+8*slopeCost c)*64^m
  let y : ℝ := g*64^m
  have p := ThermalInput.positive c
  have s : 0 < price c/4 := by positivity
  have k : Tendsto (fun β => (x+β*y)*exp (-(β*(price c/4)))) atTop (𝓝 0) := by
    have r := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (StripCooling.linear s)
    have v := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (StripCooling.linear s))
    have u := (v.const_mul x).add (r.const_mul (y/(price c/4)))
    rw [mul_zero,mul_zero,add_zero] at u
    refine u.congr' (Eventually.of_forall fun β => ?_)
    simp only [Function.comp_apply,pow_one]
    field_simp
  filter_upwards [k.eventually (gt_mem_nhds zero_lt_one),SpinRates.exponential c,
    eventually_gt_atTop (0:ℝ)] with β i j b
  have d : drift c m β = (x+β*y)*SpinRates.error c β := by
    unfold drift slack ActivityWindow.width x y g
    ring
  have f : 0 ≤ g := BoundaryBudget.positive (MarkEnvelope.total O.R c.n c.B)
  have a := zero_le_one.trans (slope_one c)
  have h : 0 ≤ x+β*y := by unfold x y; positivity
  rw [d]
  refine (mul_le_mul_of_nonneg_left j h).trans ?_
  rw [show -(β*(price c/2)) = -(β*(price c/4)) + -(β*(price c/4)) by ring,exp_add,← mul_assoc]
  exact mul_le_of_le_one_left (exp_pos _).le i.le

theorem parameters (a₀ : 0 < a) (v : a ≤ price c/4) (m : ℕ) :
    ∀ᶠ β in atTop, 0 < β ∧
      ratio (alphabet c) (β*price c/2) < 1 ∧ budget (alphabet c) (β*price c/2) ≤ 1 ∧
      0 ≤ drift c m β ∧ drift c m β ≤ 1 ∧ drift c m β ≤ exp (-(β*a)) := by
  have p := half_pos (ThermalInput.positive c)
  filter_upwards [eventually_gt_atTop (0:ℝ),SpinRates.rare c,drift_bound c m,
    (StripCooling.rare p (alphabet c)).eventually (gt_mem_nhds zero_lt_one),
    (StripCooling.small p (alphabet c)).eventually (gt_mem_nhds zero_lt_one)] with β b e f g t
  rw [mul_div_assoc]
  have y := f.trans (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left v b.le)))
  exact ⟨b,g,t.le,drift_nn c b.le e,y.trans (exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (mul_nonneg b.le a₀.le))),y⟩

theorem constants : ∃ α, 0 ≤ α ∧ ratio (alphabet c) α < 1 := by
  obtain ⟨x,t,v⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((StripCooling.rare (ThermalInput.positive c) (alphabet c)).eventually
      (gt_mem_nhds zero_lt_one))).exists
  exact ⟨x*price c,mul_nonneg t.le (ThermalInput.positive c).le,v⟩

end Dipolar.ActivityCooling
