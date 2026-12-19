module

public import Dipolar.CellComparison

/-!
# A pressure inequality between arbitrary positive temperatures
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
namespace Dipolar.CellTangent

variable {m : ℕ} {O : OrbitPair} {c : O.Setup} {q : O.Label} {D : Finset Site}
variable {β γ w v α x b R L : ℝ}
variable {δ A X Y : ℝ}

def penalty (c : O.Setup) (m : ℕ) (α : ℝ) :=
  CellVariation.strength O.R O.J * loss m (alphabet c) α + mass (slow c + fast c)

def cost (c : O.Setup) (m : ℕ) (α β γ w v R δ : ℝ) :=
  |β-γ| * penalty c m α * R + |v-w| * slopeCost c * δ

def tally (c : O.Setup) (S : Finset (Cargo (cells c) q D)) (β : ℝ) :=
  ∑ g ∈ S, exp (-(β * energy c g))

def partition (c : O.Setup) (q : O.Label) (D : Finset Site) (β w : ℝ) :=
  log (Z (gas c q D β w) D 0)

theorem tilt (o : 0 < β) (p : 0 < γ)
    {valid : Finset Site → (Cargo (cells c) q D → ℝ) → Prop}
    (u : Dilute (gas c q D β w) valid δ (β * mass (slow c + fast c))) (y : valid D 0) :
    (∑ g, (β-γ) * energy c g * chance (gas c q D β w) D 0 g) -
      D.card * ((slopeCost c * |v-w| + |β-γ| * δ * mass (slow c + fast c))*δ) ≤
      partition c q D γ v - partition c q D β w := by
  have d : |(γ-β)/β| * δ * (β * mass (slow c + fast c)) =
      |β-γ| * δ * mass (slow c + fast c) := by
    rw [abs_div, abs_of_pos o, abs_sub_comm]
    field_simp
  have r : plans (gas c q D β w) D = plans (gas c q D γ v) D := rfl
  rw [← d]
  exact HullSupport.comparison u y r (CellVariation.pair o)
    (mul_nonneg (zero_le_one.trans (slope_one c)) (abs_nonneg _)) (CellVariation.change o p)

theorem reflect (o : 0 < β) (p : 0 < γ)
    {valid : Finset Site → (Cargo (cells c) q D → ℝ) → Prop}
    (u : Dilute (gas c q D β w) valid δ (β * mass (slow c + fast c))) (y : valid D 0)
    {S : Finset (Cargo (cells c) q D)}
    (e : ∑ g, |chance (gas c q D β w) D 0 g - atom S (CellGas.cost (weights c β 0)) g| *
        size (gas c q D β w) g ≤ D.card * (loss m (alphabet c) α * R)) (d : δ*δ ≤ R) :
    tally c S β - tally c S (2*β-γ) - D.card * cost c m α β γ w v R δ ≤
      partition c q D γ v - partition c q D β w := by
  have k := CellVariation.strength_nn O.R O.J
  have t := WeightedLevels.reflect (z := fun g => (β-γ) * energy c g)
    (fun g => by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (CellVariation.limited g) (abs_nonneg (β-γ)))
    (mul_nonneg (abs_nonneg (β-γ)) k) e
  have j (g : Cargo (cells c) q D) :
      -(β * energy c g) - (β-γ)*energy c g = -((2*β-γ)*energy c g) := by ring
  simp only [CountedLevels.activity, price_at_tie o, neg_mul, j] at t
  have l : 0 ≤ mass (slow c+fast c) :=
    BoundaryBudget.positive (MarkEnvelope.total O.R c.n c.B)
  have a := mul_le_mul_of_nonneg_left d (mul_nonneg (abs_nonneg (β-γ)) l)
  refine le_trans ?_ (tilt (c := c) (v := v) o p u y)
  unfold cost penalty tally
  linarith only [t, mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) D.card)]

structure Ready (c : O.Setup) (m : ℕ) (α A X Y β w R δ : ℝ) : Prop where
  pos : 0 < β
  good : Good c β w
  limits : CellGain.Limits (tables c pos.le) m α (-(β*X)) w δ
  small : CellGain.distance (tables c pos.le) m δ ≤ 1
  error : CellGain.distance (tables c pos.le) m δ * exp (-(β*A)) ≤ R
  gap : exp (-(β*Y)) ≤ R
  tail : exp (-(m*(β*price c/2))) * budget (alphabet c) (β*price c/2) ≤ R
  square : δ*δ ≤ R

theorem finite (s : Ready c m α A X Y β w R δ)
    (f : FieldCharge.floor c q A) (j : FieldCharge.bound (tables c s.pos.le) q (-(β*X)))
    {S : Finset (Cargo (cells c) q D)} (a : ∀ g ∈ S, g.S.card ≤ m)
    (k : ∀ g : Cargo (cells c) q D, g ∉ S → Y ≤ energy c g)
    (p : 0 < γ) (v : ℝ) :
    tally c S β - tally c S (2*β-γ) - D.card * cost c m α β γ w v R δ ≤
      partition c q D γ v - partition c q D β w := by
  obtain ⟨o,b,z,l⟩ := s.good
  have e (g : Cargo (cells c) q D) (x : ℝ) (y : x ≤ energy c g) :
      CellGas.cost (weights c β 0) g ≤ -(β*x) := by
    rw [price_at_tie o, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left y o.le)
  obtain ⟨k₀,u,r,d⟩ := CellComparison.accuracy b l s.limits j s.small s.error s.gap s.tail a
    (fun g i => e g _ (k g i)) (fun g => e g _ (f D g))
  change Dilute _ k₀ δ (mass (HeatKernels.atTemp β (slow c) + HeatKernels.atTemp β (fast c))) at u
  rw [HeatKernels.combine, HeatKernels.total] at u
  exact reflect o p u r d s.square

def Bulk (c : O.Setup) (β w P : ℝ) :=
  ∀ (q : O.Label) (D : Finset Site),
    |partition c q D β w + D.card*(if O.kind q then w else 0) - D.card*P| ≤ perimeter D

theorem common (u : Good c β w) : ∃ P, Bulk c β w P := by
  obtain ⟨o,b,z,l⟩ := u
  choose p a k using l.balance
  obtain ⟨P,m⟩ := FinalPressure.common b.rates (CellTest.tests b) l
    (CellTest.stable (tables c o.le)) a k
  refine ⟨P,fun q D => ?_⟩
  have e := CellGas.system q D 0 ((tables c o.le).fields w)
  have h := m q D 0 (StaticField.zero e.main (MarkInteraction.shorter e) _ D)
  rw [FinalPressure.restored, CellInsertion.finite b l] at h
  change |partition c q D β w + D.card*(if O.kind q then w else 0) - D.card*P| ≤
    1 * (perimeter D:ℝ) at h
  rwa [one_mul] at h

def Census (c : O.Setup) (q : O.Label) (m : ℕ) (Y : ℝ) (F : ℝ → ℝ) :=
  ∃ C : ℝ, ∀ D : Finset Site, ∃ S : Finset (Cargo (cells c) q D),
    (∀ g ∈ S, g.S.card ≤ m) ∧ (∀ g, g ∉ S → Y ≤ energy c g) ∧
    ∀ x : ℝ, 0 < x → |tally c S x - D.card * F x| ≤ C * perimeter D

theorem count {F : ℝ → ℝ} (d : EnergyList.Data c q A Y F) :
    ∀ᶠ m in atTop, Census c q m Y F := by
  obtain ⟨m₀,C,l⟩ := d.counted
  filter_upwards [eventually_ge_atTop m₀] with m u
  refine ⟨C,fun D => ?_⟩
  obtain ⟨S,i,j,k⟩ := l D
  exact ⟨S,fun g y => (i g y).trans u,j,k⟩

theorem tangent {F : ℝ → ℝ} {P Q : ℝ}
    (s : Ready c m α A X Y β w R δ)
    (f : FieldCharge.floor c q A) (j : FieldCharge.bound (tables c s.pos.le) q (-(β*X)))
    (k : Census c q m Y F) (p : 0 < γ) (e : 0 < 2*β-γ)
    (u : Bulk c β w P) (l : Bulk c γ v Q) :
    F β - F (2*β-γ) - cost c m α β γ w v R δ +
      (if O.kind q then v-w else 0) ≤ Q-P := by
  obtain ⟨C,z⟩ := k
  rw [← sub_nonpos]
  refine BulkLimit.vanishing (c := 2*C+2) (fun D => ?_)
  obtain ⟨S,a,h,t⟩ := z D
  have i := finite s f j a h p v
  have k₀ := (abs_le.mp (u q D)).1
  have k₁ := (abs_le.mp (l q D)).2
  have x := (abs_le.mp (t β s.pos)).1
  have y := (abs_le.mp (t (2*β-γ) e)).2
  cases b : O.kind q <;> simp only [b, Bool.false_eq_true, ↓reduceIte] at k₀ k₁ ⊢ <;>
    linarith only [i,k₀,k₁,x,y]

end Dipolar.CellTangent
