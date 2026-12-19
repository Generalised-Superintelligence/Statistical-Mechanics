module

public import Dipolar.LevelConvexity

/-!
# Derivative of the displacement through every counted level below twice the gap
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
namespace Dipolar.TangentTransfer

variable {m : ℕ} {O : OrbitPair} {c : O.Setup} {q q₀ q₁ : O.Label}
variable {β γ α A X Y r b P Q : ℝ} {w F G : ℝ → ℝ}
variable {B θ : ℝ}

theorem scaled (o : 0 < β) (v : r ≤ A+b) {f g d N : ℝ}
    (s : |f-g| ≤ N * exp (-(β*A))) (i : 0 ≤ N)
    (l : |d-(f-g)| ≤ 4*CellSecant.tail c m α r β + 4*CellSecant.error c b β*|f-g|) :
    |exp (β*B) * (d-(f-g))| ≤ (4*|penalty c m α| + 4*slopeCost c*N+1) *
      exp (-(β*(r-B))) := by
  have z := zero_le_one.trans (slope_one c)
  have q : exp (-(β*b)) * exp (-(β*A)) ≤ exp (-(β*r)) := by
    rw [← exp_add, exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left v o.le]
  have k : 0 ≤ 4*CellSecant.error c b β := by unfold CellSecant.error; positivity
  have y := mul_le_mul_of_nonneg_left q (show 0 ≤ 4*slopeCost c*N by positivity)
  have t := l.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left s k))
  unfold CellSecant.tail CellSecant.error at t
  rw [abs_mul, abs_of_pos (exp_pos _), show -(β*(r-B)) = β*B + -(β*r) by ring,
    exp_add, mul_left_comm _ (exp (β*B))]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  linarith only [t,y,exp_pos (-(β*r)),mul_le_mul_of_nonneg_right (le_abs_self (penalty c m α))
    (exp_pos (-(β*r))).le]

theorem derivative (good : ∀ᶠ β in atTop, Good c β (w β))
    (u : O.kind q₀ = false) (j : O.kind q₁ = true)
    (f : EnergyList.Data c q₀ A Y F) (g : EnergyList.Data c q₁ A Y G)
    (p : 0 < A) (z : A ≤ B) (y : B < Y) (d : mass (slow c + fast c) ≤ θ*c.κ)
    (n : 0 ≤ θ) (l : θ ≤ 1) (q : B < 2*((1-θ)*A))
    (hw : ∀ᶠ β in atTop, DifferentiableAt ℝ w β)
    (hf : ∀ᶠ β in atTop, DifferentiableAt ℝ F β)
    (hg : ∀ᶠ β in atTop, DifferentiableAt ℝ G β) :
    Close (wave B (deriv w)) (wave B (deriv (F-G))) := by
  obtain ⟨m,α,r,b,r₀,b₀,k,t⟩ := TangentLimit.control good u j f g p z y d n l q
  obtain ⟨M,a₀,s⟩ := LevelConvexity.bounded f p
  obtain ⟨N,a₁,h⟩ := LevelConvexity.bounded g p
  have i := zero_le_one.trans (slope_one c)
  apply ExpClose.normalize
  refine ⟨r-B,4*|penalty c m α| + 4*slopeCost c*(M+N)+1,sub_pos.mpr r₀,by positivity,?_⟩
  filter_upwards [CellSecant.calibrated b₀ t,eventually_gt_atTop (1:ℝ),hw,hf,hg]
    with β e o w₀ w₁ w₂
  have a := e _ _ _ w₁.hasDerivAt w₂.hasDerivAt w₀.hasDerivAt
  rw [deriv_sub w₁ w₂]
  refine scaled (zero_lt_one.trans o) k ?_ (add_nonneg a₀ a₁) a
  rw [add_mul]
  exact (abs_sub ..).trans (add_le_add (s _ o _ w₁.hasDerivAt) (h _ o _ w₂.hasDerivAt))

end Dipolar.TangentTransfer
