module

public import Dipolar.CellGain

/-!
# Summing several low-lying energies in the pressure

Counts are needed up to an error proportional to the perimeter.
The pressure of the two phases is compared on the same strip.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.EdgeBoundary Dipolar.BoundaryBudget
open Dipolar.CellLabels Dipolar.OuterTile Dipolar.CellScore Dipolar.CellTest
open Dipolar.StripStep Dipolar.TunedStrip Dipolar.ShapeRecord
open Thermal Thermal.FillingCode Thermal.SecantRoot Thermal.FirstLevel
open scoped Classical
open Dipolar.CellInsertion
open Dipolar.CellGain (Limits distance)
namespace Dipolar.CellExpansion

variable {A Λ W Ω : Type} [Zero W] {M : CellLabels.System A Λ}
variable [Fintype A] {E : Input M W Ω} {z : ℕ → ℝ} {w α x y δ : ℝ} {m : ℕ}
variable {q : Λ} {D : Finset Site}

def count (P : Weights M W) (q : Λ) (m : ℕ) (R y : ℝ) :=
  ∃ C : ℝ, ∀ D : Finset Site, ∃ S : Finset (Cargo M q D),
    |CountedLevels.activity S (CellGas.cost P) - D.card * R| ≤ C * perimeter D ∧
    (∀ g ∈ S, g.S.card ≤ m) ∧
    (∀ g : Cargo M q D, g.S.card ≤ m → g ∉ S → CellGas.cost P g ≤ y)

def interval (E : Input M W Ω) (m : ℕ) (α δ R y p : ℝ) :=
  let d := distance E m δ
  exp (-d)*R ≤ p ∧ p ≤ exp d*R + error m (rate A) α E.τ y d

variable (b : Estimates E) (r : Roots (data E) z w) (d : Limits E m α x w δ)
include b r d

theorem bulk {R p : ℝ} (j : FieldCharge.bound E q x) (c : count (E.P 0) q m R y)
    (h : ∀ D : Finset Site,
      |FinalPressure.free (data E) w q D 0 - D.card*p| ≤ E.c*perimeter D) :
    interval E m α δ R y p := by
  obtain ⟨C,t⟩ := c
  constructor
  · rw [← sub_nonpos]
    refine BulkLimit.vanishing (c := E.c + C*exp (-distance E m δ)) (fun D => ?_)
    obtain ⟨S,v,a,f⟩ := t D
    have g := (CellGain.estimate b r d j a f).1
    have l := mul_le_mul_of_nonneg_right (abs_le.mp v).1 (exp_pos (-distance E m δ)).le
    linarith only [l,g,(abs_le.mp (h D)).2]
  rw [← sub_nonpos]
  refine BulkLimit.vanishing (c := E.c + C*exp (distance E m δ)) (fun D => ?_)
  obtain ⟨S,v,a,f⟩ := t D
  have g := (CellGain.estimate b r d j a f).2
  have l := mul_le_mul_of_nonneg_right (abs_le.mp v).2 (exp_pos (distance E m δ)).le
  linarith only [l,g,(abs_le.mp (h D)).1]

theorem both {q₀ q₁ : Λ} {R₀ R₁ : ℝ}
    (a : E.phase q₀ = false) (p : E.phase q₁ = true)
    (j : FieldCharge.bound E q₀ x) (k : FieldCharge.bound E q₁ x)
    (s : count (E.P 0) q₀ m R₀ y) (t : count (E.P 0) q₁ m R₁ y) :
    ∃ P, interval E m α δ R₀ y P ∧ interval E m α δ R₁ y (P-w) := by
  choose v h l using r.balance
  obtain ⟨P,u⟩ := FinalPressure.common b.rates (CellTest.tests b) r (CellTest.stable E) h l
  have o (D : Finset Site) : StaticField.allowed E.m E.v E.r D 0 := by
    have e := CellGas.system q₀ D 0 (E.fields w)
    exact StaticField.zero e.main (MarkInteraction.shorter e) E.m D
  refine ⟨P,bulk b r d j s (fun D => ?_),bulk b r d k t (fun D => ?_)⟩
  · have z := u q₀ D 0 (o D)
    change |FinalPressure.free (data E) w q₀ D 0 + D.card*(if E.phase q₀ then w else 0) -
      D.card*P| ≤ E.c*perimeter D at z
    simpa only [a,Bool.false_eq_true,↓reduceIte,mul_zero,add_zero] using z
  have z := u q₁ D 0 (o D)
  change |FinalPressure.free (data E) w q₁ D 0 + D.card*(if E.phase q₁ then w else 0) -
    D.card*P| ≤ E.c*perimeter D at z
  rw [p,ite_eq_left rfl] at z
  rw [mul_sub,sub_sub_eq_add_sub]
  exact z

end Dipolar.CellExpansion
