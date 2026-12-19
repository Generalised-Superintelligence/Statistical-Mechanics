module

public import Dipolar.CellSecant
public import Dipolar.SecondActivity

/-!
# An exponentially accurate derivative for a finite energy list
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
open Dipolar.CellSecant
namespace Dipolar.TangentLimit

variable {m : ℕ} {O : OrbitPair} {c : O.Setup} {q q₀ q₁ : O.Label}
variable {β γ α A X Y r b P Q : ℝ} {w F G : ℝ → ℝ}
variable {B θ a : ℝ}

theorem prepared (good : ∀ᶠ β in atTop, Good c β (w β)) (hb : 0 < b)
    (ha : 0 < a) (k : a < b) (l : b < X) (z : X ≤ A) (s : r ≤ 2*a)
    (i : r ≤ Y) (y : X ≤ Y) (p : Y ≤ m*(price c/2))
    (d : 0 ≤ α) (e : ratio (alphabet c) α < 1)
    (u : ∀ᶠ β in atTop, |w β| ≤ 8*exp (-(β*b))) :
    ∀ᶠ β in atTop, Ready c m α A X Y β (w β) (exp (-(β*r))) (exp (-(β*b))) := by
  have t := ColdLimit.limits c hb l (y.trans p) d e u
  filter_upwards [good, t, ColdLimit.improved c m k] with β g v h
  have o := g.choose
  obtain ⟨v₀,v₁⟩ := v o
  refine ⟨o,g,v₀,?_,?_,?_,?_,?_⟩
  · rw [ColdLimit.exact]
    exact h.2.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg o.le ha.le)))
  · rw [ColdLimit.exact]
    refine (mul_le_mul_of_nonneg_right h.2 (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp, ← neg_add, ← mul_add]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (by linarith only [s,k,l,z]) o.le)
  · exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left i o.le))
  · refine (mul_le_of_le_one_right (exp_pos _).le v₁).trans ?_
    exact exp_le_exp.mpr (neg_le_neg ((mul_le_mul_of_nonneg_left (i.trans p) o.le).trans_eq
      (by ring)))
  rw [← exp_add, exp_le_exp, ← neg_add, ← mul_add]
  exact neg_le_neg (mul_le_mul_of_nonneg_left (by linarith only [s,k]) o.le)

theorem control (good : ∀ᶠ β in atTop, Good c β (w β))
    (u : O.kind q₀ = false) (j : O.kind q₁ = true)
    (f : EnergyList.Data c q₀ A Y F) (g : EnergyList.Data c q₁ A Y G)
    (p : 0 < A) (z : A ≤ B) (y : B < Y) (d : mass (slow c + fast c) ≤ θ*c.κ)
    (n : 0 ≤ θ) (l : θ ≤ 1) (q : B < 2*((1-θ)*A)) :
    ∃ m α r b, B < r ∧ 0 < b ∧ r ≤ A+b ∧ ∀ᶠ β in atTop, Estimate c m α r b w F G β := by
  let X := (1-θ)*A
  have hx : X ≤ A := mul_le_of_le_one_left p.le (by linarith only [n])
  obtain ⟨r,hr,e⟩ := exists_between (lt_min y q)
  obtain ⟨e₀,e₁⟩ := lt_min_iff.mp e
  obtain ⟨a,k,t⟩ := exists_between (show r/2 < X by unfold X; linarith only [e₁])
  obtain ⟨b,i,o⟩ := exists_between t
  have v : 0 < a := by linarith only [p,z,hr,k]
  obtain ⟨α,a₀,a₁⟩ := ActivityCooling.constants c
  obtain ⟨m,m₀,m₁,h⟩ := ((CellTangent.count f).and ((CellTangent.count g).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Y/(price c/2)))))).exists
  have p₀ := (div_le_iff₀ (half_pos (ThermalInput.positive c))).mp h
  have v₀ := ColdLimit.movement good u j f.floor g.floor (o.trans_le hx)
  refine ⟨m,α,r,b,hr,v.trans i,by linarith only [hx,k,i,o],?_⟩
  filter_upwards [prepared good (v.trans i) v i o hx (show r ≤ 2*a by linarith only [k])
    e₀.le (hx.trans (z.trans y.le)) p₀ a₀ a₁ v₀] with β s
  exact estimate s u j f.floor g.floor (FieldCharge.protect s.pos f.floor d n l)
    (FieldCharge.protect s.pos g.floor d n l) m₀ m₁

end Dipolar.TangentLimit
