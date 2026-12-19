module

public import Dipolar.CellExpansion
public import Thermal.ExponentialTransfer

/-!
# Recovering an exponential rate from the minimum excitation energy

An empty list below the first level bounds the displacement itself.
The field estimate then yields a better rate for the insertion error.
-/

@[expose] public section
noncomputable section
open Finset Real Filter Topology Dipolar.PlaneKernel Dipolar.EdgeBoundary
open Dipolar.GibbsStability Dipolar.SpinCutoff Dipolar.ThermalInput
open Dipolar.LabelSlope Dipolar.CellHamiltonian Dipolar.UniformDeletion
open Dipolar.CellInsertion Dipolar.ThermalArc
open Thermal Thermal.FillingCode Thermal.FirstLevel Thermal.Arrhenius
open scoped Classical
open Dipolar.ActivityCooling Dipolar.OuterTile Dipolar.SpinWindow
open Dipolar.ThermalDisplacement
open Dipolar.BoundaryBudget (mass)
open Thermal.ExponentialTransfer
namespace Dipolar.ColdLimit

variable {m : ℕ} {O : OrbitPair} {A B X Y α β a b r N p : ℝ} {c : O.Setup}
  {w R R₀ R₁ : ℝ → ℝ} {q q₀ q₁ : O.Label}

theorem vacant (a : ℝ) (f : FieldCharge.floor c q A) : level c q a (A-a) 0 := by
  refine ⟨0,0,fun D => ⟨∅,by simp,by simp,fun g _ => ?_⟩⟩
  rw [add_sub_cancel]
  exact f D g

theorem movement (good : ∀ᶠ β in atTop, Good c β (w β))
    (u : O.kind q₀ = false) (j : O.kind q₁ = true)
    (f : FieldCharge.floor c q₀ A) (g : FieldCharge.floor c q₁ A)
    (p : b < A) :
    ∀ᶠ β in atTop, |w β| ≤ 8 * exp (-(β*b)) := by
  obtain ⟨d,C,i,_,t⟩ := ThermalDisplacement.shift good (sub_pos.mpr p)
    le_rfl le_rfl u j (vacant b f) (vacant b g)
  filter_upwards [t,constant i C] with β e t
  rw [sub_zero,sub_zero,abs_mul,abs_of_pos (exp_pos _)] at e
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm |w β|]
  have k : C*exp (-(β*d)) ≤ 1 := by simpa using t
  linarith only [e,k]

def refined (c : O.Setup) (m : ℕ) (b β : ℝ) :=
  slack m (exp (-(β*b))) (β*mass (slow c+fast c)) (slopeCost c * (8*exp (-(β*b))))

theorem exact (c : O.Setup) (o : 0 ≤ β) (m : ℕ) (b : ℝ) :
    CellGain.distance (tables c o) m (exp (-(β*b))) = refined c m b β := by
  change slack _ _ (mass (HeatKernels.atTemp β (slow c)+HeatKernels.atTemp β (fast c))) _ = _
  rw [HeatKernels.combine,HeatKernels.total]
  rfl

theorem improved (c : O.Setup) (m : ℕ) (l : a < b) :
    ∀ᶠ β : ℝ in atTop, 0 ≤ refined c m b β ∧ refined c m b β ≤ exp (-(β*a)) := by
  let F := mass (slow c+fast c)
  have r : 0 ≤ F := BoundaryBudget.positive (MarkEnvelope.total O.R c.n c.B)
  have n := zero_le_one.trans (slope_one c)
  filter_upwards [absorb l (2+(2+8*slopeCost c)*64^m) (F*64^m),
    eventually_ge_atTop (0:ℝ)] with β i j
  have v : refined c m b β =
      (2+(2+8*slopeCost c)*64^m+β*(F*64^m))*exp (-(β*b)) := by
    unfold refined slack ActivityWindow.width F
    ring
  rw [v]
  exact ⟨by positivity,i⟩

theorem limits (c : O.Setup) (v : 0 < b) (l : b < X)
    (p : X ≤ m*(price c/2)) (q : 0 ≤ α) (e : ratio (alphabet c) α < 1)
    (k : ∀ᶠ β in atTop, |w β| ≤ 8*exp (-(β*b))) :
    ∀ᶠ β in atTop, ∀ z : 0 < β,
      CellGain.Limits (tables c z.le) m α (-(β*X)) (w β) (exp (-(β*b))) ∧
      budget (alphabet c) (β*price c/2) ≤ 1 := by
  have i : 0 < price c/4 := by have := ThermalInput.positive c; positivity
  filter_upwards [k,parameters c i le_rfl m,frequency l m (alphabet c) α,
    absorb v 2 (3*mass (slow c+fast c))] with β d y f u
  intro z
  obtain ⟨_,g,h,_,j,_⟩ := y
  refine ⟨⟨q,e,g,(exp_pos _).le,?_,d,?_,f (β*price c) ?_ h⟩,h⟩
  · change (2+3*mass (HeatKernels.atTemp β (slow c)+HeatKernels.atTemp β (fast c))) *
      exp (-(β*b)) ≤ 1
    rw [HeatKernels.combine,HeatKernels.total]
    rw [mul_zero,neg_zero,exp_zero] at u
    linarith only [u]
  · rwa [ActivityCooling.identity]
  exact (mul_le_mul_of_nonneg_left p z.le).trans_eq (by ring)

end Dipolar.ColdLimit
