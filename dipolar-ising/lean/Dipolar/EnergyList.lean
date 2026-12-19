module

public import Dipolar.ColdLimit

/-!
# A spectrum with a perimeter discrepancy

The list can include several levels below the cutoff. All bounds
use the original, unshifted interaction. A common term in the two
lists is kept until the pressure difference is taken.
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
open Dipolar.ColdLimit
namespace Dipolar.EnergyList

variable {m : ℕ} {O : OrbitPair} {A B X Y α β a b r N p : ℝ} {c : O.Setup}
  {w R R₀ R₁ : ℝ → ℝ} {q q₀ q₁ : O.Label}

structure Data (c : O.Setup) (q : O.Label) (A Y : ℝ) (R : ℝ → ℝ) : Prop where
  floor : FieldCharge.floor c q A
  growth : ∃ N : ℝ, 0 ≤ N ∧ ∀ β : ℝ, 0 < β → 0 ≤ R β ∧ R β ≤ N*exp (-(β*A))
  counted : ∃ m₀ : ℕ, ∃ C : ℝ, ∀ D : Finset Site, ∃ S : Finset (Cargo (cells c) q D),
    (∀ g ∈ S, g.S.card ≤ m₀) ∧
    (∀ g : Cargo (cells c) q D, g ∉ S → Y ≤ energy c g) ∧
    ∀ β : ℝ, 0 < β →
      |(∑ g ∈ S, exp (-(β * energy c g))) - D.card * R β| ≤ C * perimeter D

theorem counts (f : Data c q A Y R) :
    ∀ᶠ m in atTop, ∀ β : ℝ, 0 < β →
      CellExpansion.count (weights c β 0) q m (R β) (-(β*Y)) := by
  obtain ⟨m₀,C,w⟩ := f.counted
  filter_upwards [eventually_ge_atTop m₀] with m e
  intro β b
  refine ⟨C,fun D => ?_⟩
  obtain ⟨S,i,j,k⟩ := w D
  refine ⟨S,?_,fun g h => (i g h).trans e,fun g _ h => ?_⟩
  · simp only [CountedLevels.activity,price_at_tie b,neg_mul]
    exact k β b
  rw [price_at_tie b,neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_left (j g h) b.le)

theorem measure (v : 0 < β) (j : 0 ≤ N) (k : 0 ≤ R β ∧ R β ≤ N*exp (-(β*A)))
    (o : B+r ≤ A+a) (f : B+r ≤ Y)
    (l : Y ≤ m*(price c/2))
    (g : 0 ≤ refined c m b β) (d : refined c m b β ≤ exp (-(β*a))) (t : 0 < a)
    (u : 0 ≤ multiplicity m (alphabet c) α) (s : budget (alphabet c) (β*price c/2) ≤ 1)
    (y : CellExpansion.interval (tables c v.le) m α (exp (-(β*b))) (R β) (-(β*Y)) p) :
    |exp (β*B)*(p-R β)| ≤ cost N (multiplicity m (alphabet c) α) * exp (-(β*r)) := by
  unfold CellExpansion.interval at y
  rw [ColdLimit.exact] at y
  have e := d.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg v.le t.le)))
  have z : β*(B+r) ≤ m*(β*price c/2) :=
    (mul_le_mul_of_nonneg_left (f.trans l) v.le).trans_eq (by ring)
  exact transfer v.le k.1 k.2 j o f g e d y.1 y.2 s z u

theorem displacement (good : ∀ᶠ β in atTop, Good c β (w β))
    (u : O.kind q₀ = false) (j : O.kind q₁ = true)
    (f : Data c q₀ A Y R₀) (g : Data c q₁ A Y R₁)
    (z : A ≤ B) (y : B < Y) {θ : ℝ} (d : mass (slow c + fast c) ≤ θ*c.κ)
    (n : 0 ≤ θ) (l : θ ≤ 1) (k : B < A+(1-θ)*A) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ β in atTop,
      |exp (β*B)*(w β - (R₀ β - R₁ β))| ≤ C * exp (-(β*r)) := by
  let X := (1-θ)*A
  have x : 0 < X := by unfold X; linarith only [k,z]
  have hA : 0 < A := pos_of_mul_pos_right x (sub_nonneg.mpr l)
  have hX : X ≤ A := mul_le_of_le_one_left hA.le (by linarith only [n])
  obtain ⟨b,o,t⟩ := exists_between (show B-A < X by unfold X; linarith only [k])
  obtain ⟨a,i,s⟩ := exists_between o
  let r := min (A+a-B) (Y-B)
  have v : 0 < r := lt_min (by linarith only [i]) (sub_pos.mpr y)
  have v₀ : 0 < a := by linarith only [i,z]
  have e : B+r ≤ A+a := by linarith only [show r ≤ A+a-B from min_le_left ..]
  have h : B+r ≤ Y := by linarith only [show r ≤ Y-B from min_le_right ..]
  obtain ⟨α,p,q⟩ := constants c
  obtain ⟨m,p₀,p₁,t₁⟩ := ((counts f).and ((counts g).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Y/(price c/2)))))).exists
  have w₁ : Y ≤ m*(price c/2) := (div_le_iff₀ (half_pos (ThermalInput.positive c))).mp t₁
  let M := multiplicity m (alphabet c) α
  have v₁ : 0 ≤ M := mul_nonneg (exp_pos _).le (nonnegative (ThermalInput.base c) q)
  obtain ⟨L,hL,ℓ⟩ := f.growth
  obtain ⟨U,hU,ν⟩ := g.growth
  have h₂ := movement good u j f.floor g.floor (t.trans_le hX)
  have h₃ := limits c (v₀.trans s) t (hX.trans (z.trans (y.le.trans w₁))) p q h₂
  refine ⟨r,cost L M + cost U M,v,by unfold Arrhenius.cost; positivity,?_⟩
  filter_upwards [good,improved c m s,h₃] with β w₂ y₂ y₃
  obtain ⟨β₀,k,_,w₀⟩ := w₂
  obtain ⟨a₀,a₁⟩ := y₃ β₀
  obtain ⟨P,r₀,r₁⟩ := CellExpansion.both k w₀ a₀ u j
    (FieldCharge.protect β₀ f.floor d n l) (FieldCharge.protect β₀ g.floor d n l)
    (p₀ β β₀) (p₁ β β₀)
  have t₀ := measure β₀ hL (ℓ β β₀) e h w₁ y₂.1 y₂.2 v₀ v₁ a₁ r₀
  have t₁ := measure β₀ hU (ν β β₀) e h w₁ y₂.1 y₂.2 v₀ v₁ a₁ r₁
  rw [show w β - (R₀ β - R₁ β) =
    (P - R₀ β) - (P-w β - R₁ β) by ring,mul_sub,add_mul]
  exact (abs_sub ..).trans (add_le_add t₀ t₁)

end Dipolar.EnergyList
