module

public import Dipolar.CellTangent
public import Thermal.ReflectedSecant

/-!
# Cancellation of the common pressure before taking derivatives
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
namespace Dipolar.CellSecant

variable {m : ℕ} {O : OrbitPair} {c : O.Setup} {q q₀ q₁ : O.Label}
variable {β γ α A X Y r b P Q : ℝ} {w F G : ℝ → ℝ}

def tail (c : O.Setup) (m : ℕ) (α r β : ℝ) :=
  penalty c m α * exp (-(β*r))

def error (c : O.Setup) (b β : ℝ) :=
  slopeCost c * exp (-(β*b))

def Estimate (c : O.Setup) (m : ℕ) (α r b : ℝ)
    (w F G : ℝ → ℝ) (β : ℝ) :=
  Good c β (w β) ∧
  ∀ P, Bulk c β (w β) P → ∀ γ, 0 < γ → 0 < 2*β-γ → ∀ Q, Bulk c γ (w γ) Q →
    let k := |γ-β| * tail c m α r β + |w γ - w β| * error c b β
    F β - F (2*β-γ) - k ≤ Q-P ∧
    G β - G (2*β-γ) - k + (w γ-w β) ≤ Q-P

theorem estimate (s : Ready c m α A X Y β (w β) (exp (-(β*r))) (exp (-(β*b))))
    (u : O.kind q₀ = false) (j : O.kind q₁ = true)
    (f₀ : FieldCharge.floor c q₀ A) (f₁ : FieldCharge.floor c q₁ A)
    (a₀ : FieldCharge.bound (tables c s.pos.le) q₀ (-(β*X)))
    (a₁ : FieldCharge.bound (tables c s.pos.le) q₁ (-(β*X)))
    (k₀ : Census c q₀ m Y F) (k₁ : Census c q₁ m Y G) :
    Estimate c m α r b w F G β := by
  refine ⟨s.good,fun P p γ i d Q q => ?_⟩
  have y := tangent s f₀ a₀ k₀ i d p q
  have z := tangent s f₁ a₁ k₁ i d p q
  simp only [CellTangent.cost, u, j, Bool.false_eq_true, ↓reduceIte, add_zero, mul_assoc,
    abs_sub_comm β γ] at y z
  exact ⟨y,z⟩

theorem both (s : Estimate c m α r b w F G β) (t : Estimate c m α r b w F G γ)
    (i : 0 < 2*β-γ) (j : 0 < 2*γ-β) :
    below F G w (tail c m α r) (error c b) β γ ∧
    below G F (-w) (tail c m α r) (error c b) β γ := by
  obtain ⟨P,p⟩ := common s.1
  obtain ⟨Q,q⟩ := common t.1
  have x := s.2 P p γ t.1.choose i Q q
  have y := t.2 Q q β s.1.choose j P p
  rw [abs_sub_comm β γ, abs_sub_comm (w β) (w γ)] at y
  unfold below
  constructor
  · linarith only [x.1,y.2]
  simp only [Pi.neg_apply, neg_sub_neg, abs_sub_comm (w β) (w γ)]
  linarith only [x.2,y.1]

theorem derivative (u : ∀ᶠ β in atTop, Estimate c m α r b w F G β) :
    ∀ᶠ β in atTop, ∀ f g v : ℝ, HasDerivAt F f β → HasDerivAt G g β → HasDerivAt w v β →
      |v-(f-g)| ≤ 2*tail c m α r β + 2*error c b β*|v| := by
  obtain ⟨x,l⟩ := eventually_atTop.1 u
  filter_upwards [eventually_gt_atTop x, eventually_gt_atTop (0:ℝ)] with β d o
  intro f g v i j k
  refine ReflectedSecant.bracket i j k (by unfold tail; fun_prop)
    (by unfold error; fun_prop) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show β < 2*β by linarith only [o]))] with γ y z
  have h : β < γ := y
  exact both (l β d.le) (l γ (d.trans h).le) (sub_pos.mpr z) (by linarith only [h,o])

theorem calibrated (hb : 0 < b) (u : ∀ᶠ β in atTop, Estimate c m α r b w F G β) :
    ∀ᶠ β in atTop, ∀ f g v : ℝ, HasDerivAt F f β → HasDerivAt G g β → HasDerivAt w v β →
      |v-(f-g)| ≤ 4*tail c m α r β + 4*error c b β*|f-g| := by
  filter_upwards [derivative u, Thermal.ExponentialTransfer.constant hb (4*slopeCost c)]
    with β e p
  intro f g v i j k
  have z := zero_le_one.trans (slope_one c)
  apply ReflectedSecant.absorb (e f g v i j k) (by unfold error; positivity)
  simpa only [error, ← mul_assoc, mul_zero, neg_zero, exp_zero] using p

end Dipolar.CellSecant
