module

public import Dipolar.ActivityCooling

/-!
# The displacement of a crossing with an isolated first level

Energies here are those of the infinite lattice with the original
exchange. The pressure comparison takes place at the moving exchange.
The two reference patterns need not have the same period.
-/

@[expose] public section
noncomputable section
open Finset Real Filter Topology Dipolar.PlaneKernel Dipolar.EdgeBoundary
open Dipolar.GibbsStability Dipolar.SpinCutoff Dipolar.ThermalInput
open Dipolar.LabelSlope Dipolar.CellHamiltonian Dipolar.UniformDeletion
open Dipolar.LevelDensity Dipolar.CellInsertion Dipolar.ThermalArc
open Thermal Thermal.FillingCode Thermal.FirstLevel Thermal.Arrhenius
open scoped Classical
open Dipolar.ActivityCooling Dipolar.OuterTile Dipolar.SpinWindow
namespace Dipolar.ThermalDisplacement

variable {m : ℕ} {O : OrbitPair} {A γ α β a ρ ρ₀ ρ₁ p : ℝ} {c : O.Setup}
  {w : ℝ → ℝ} {q q₀ q₁ : O.Label}

def energy (c : O.Setup) {q : O.Label} {D : Finset Site} (g : Cargo (cells c) q D) :=
  O.R.difference O.J (box g) q.val (view g.x)

def level (c : O.Setup) (q : O.Label) (A γ ρ : ℝ) :=
  ∃ m₀ : ℕ, ∃ C : ℝ, ∀ D : Finset Site, ∃ S : Finset (Cargo (cells c) q D),
    |(S.card:ℝ) - D.card*ρ| ≤ C * perimeter D ∧
    (∀ g ∈ S, g.S.card ≤ m₀ ∧ energy c g = A) ∧
    (∀ g : Cargo (cells c) q D, g ∉ S → A+γ ≤ energy c g)

theorem price_at_tie (b : 0 < β) {D : Finset Site} (g : Cargo (cells c) q D) :
    CellGas.cost (weights c β 0) g = -β * energy c g := by
  have h := recover g.valid.1
  have u : CellLabels.base (cells c) (lift c.d (view g.x)) q (box g) := by
    rw [h]
    exact g.valid.2.1
  have v := BinaryEnergy.at_tie c b q _ _ u
  rw [h] at v
  exact v

theorem counts (d : level c q A γ ρ) :
    ∀ᶠ m in atTop, ∀ β : ℝ, 0 < β →
      LevelDensity.count (weights c β 0) q m (-(β*A)) (-(β*(A+γ))) ρ := by
  obtain ⟨m₀,C,u⟩ := d
  filter_upwards [eventually_ge_atTop m₀] with m k
  intro β b
  refine ⟨C,fun D => ?_⟩
  obtain ⟨S,e,v,r⟩ := u D
  refine ⟨S,e,fun g i => ⟨(v g i).1.trans k,?_⟩,fun g _ i => ?_⟩
  · rw [price_at_tie b,(v g i).2,neg_mul]
  rw [price_at_tie b,neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_left (r g i) b.le)

theorem scaled (b : 0 < β) (r : 0 ≤ ρ) (u : a ≤ γ)
    (n : A+a ≤ m*(price c/2)) (z : 0 ≤ multiplicity m (alphabet c) α)
    (s : budget (alphabet c) (β*price c/2) ≤ 1)
    (l : 0 ≤ drift c m β) (k : drift c m β ≤ 1) (j : drift c m β ≤ exp (-(β*a)))
    (v : interval (tables c b.le) m α (-(β*A)) (-(β*(A+γ))) ρ p) :
    |exp (β*A)*p-ρ| ≤ cost ρ (multiplicity m (alphabet c) α) * exp (-(β*a)) := by
  unfold interval expense at v
  rw [ActivityCooling.identity] at v
  have e : β*(A+a) ≤ m*(β*price c/2) :=
    (mul_le_mul_of_nonneg_left n b.le).trans_eq (by ring)
  exact Arrhenius.scale r l k j (sub_le_iff_le_add'.mpr v.2) v.1 z
    (residual b.le u e k s z)

theorem shift (good : ∀ᶠ β in atTop, Good c β (w β))
    (p : 0 < γ) (v : 0 ≤ ρ₀) (s : 0 ≤ ρ₁)
    (u : O.kind q₀ = false) (j : O.kind q₁ = true)
    (f : level c q₀ A γ ρ₀) (g : level c q₁ A γ ρ₁) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ β in atTop,
      |exp (β*A) * w β - (ρ₀-ρ₁)| ≤ C * exp (-(β*a)) := by
  let a := min γ (price c/4)
  have y := ThermalInput.positive c
  have d : 0 < a := lt_min p (by positivity)
  obtain ⟨α,t,e⟩ := constants c
  obtain ⟨m,h₀,h₁,h₂⟩ := ((counts f).and ((counts g).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((A+a)/(price c/2)))))).exists
  have w₁ : A+a ≤ m*(price c/2) := (div_le_iff₀ (half_pos y)).mp h₂
  let M := multiplicity m (alphabet c) α
  have v₁ : 0 ≤ M := mul_nonneg (exp_pos _).le (nonnegative (ThermalInput.base c) e)
  refine ⟨a,cost ρ₀ M + cost ρ₁ M,d,by unfold Arrhenius.cost; positivity,?_⟩
  filter_upwards [good,parameters c d (min_le_right ..) m] with β z t₁
  obtain ⟨b,h,z,r⟩ := z
  obtain ⟨_,i,l,n,k,o⟩ := t₁
  obtain ⟨P,x,y⟩ := LevelDensity.both h r t e i u j (h₀ β b) (h₁ β b)
  have e₀ := scaled b v (min_le_left ..) w₁ v₁ l n k o x
  have e₁ := scaled b s (min_le_left ..) w₁ v₁ l n k o y
  rw [show exp (β*A)*w β - (ρ₀-ρ₁) =
    (exp (β*A)*P - ρ₀) - (exp (β*A)*(P-w β) - ρ₁) by ring,add_mul]
  exact (abs_sub ..).trans (add_le_add e₀ e₁)

end Dipolar.ThermalDisplacement
